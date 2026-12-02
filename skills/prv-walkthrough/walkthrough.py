#!/usr/bin/env python3
"""Build a prv walkthrough: a scratch worktree whose one commit marks the code to explain,
with a prv review note on each mark.

  walkthrough.py create SPEC.json [--serve] [--prv PRV]
  walkthrough.py clean NAME

Run it inside the repository (any checkout of it). SPEC.json:

  {
    "name":    "request-path-walkthrough",    # worktree dir ../<name> and local branch <name>
    "base":    "HEAD",                         # commit to walk through (default HEAD)
    "show_from": "<rev>",                      # optional: prv shows show_from..HEAD (default base),
                                               # e.g. the PR's merge base to show the PR diff too
    "summary": "markdown shown on top",
    "patches": ["extra-test.patch"],           # optional, applied before the marks
    "steps": [
      {"path": "src/server.cc", "line": 120, "label": "1",
       "marker": "the request enters here",    # one line, becomes a code comment
       "note": "markdown shown beside the mark"}
    ]
  }

Step lines are 1-based and count the file as it is at base with the patches applied.
Step paths are relative to the repository root, and not inside a submodule; relative patch
paths, to the spec's directory.
Each mark is inserted above its line, so prv can anchor a note there even when the line
itself is outside the change.
"""
import argparse
import fcntl
import json
import os
import posixpath
import re
import shlex
import signal
import subprocess
import sys
import time

COMMENT = {
    ".py": "#", ".sh": "#", ".bash": "#", ".yaml": "#", ".yml": "#", ".toml": "#",
    ".cmake": "#", ".txt": "#", ".rb": "#", ".pl": "#",
    ".lua": "--", ".sql": "--", ".hs": "--",
}


def die(msg):
    print(f"walkthrough: {msg}", file=sys.stderr)
    sys.exit(1)


def git(*args, cwd=None, capture=True):
    r = subprocess.run(["git", *args], cwd=cwd, text=True,
                       stdout=subprocess.PIPE if capture else None, stderr=subprocess.PIPE)
    if r.returncode != 0:
        die(f"git {' '.join(args)} failed: {r.stderr.strip()}")
    return r.stdout.strip() if capture else ""


def comment_prefix(path, step):
    if step.get("comment"):
        return step["comment"]
    base = os.path.basename(path)
    if base == "CMakeLists.txt" or base == "Makefile":
        return "#"
    return COMMENT.get(os.path.splitext(path)[1], "//")


def insert_marks(root, steps):
    """Insert one comment line above each step's line. Returns {step index: line of its mark}."""
    by_file = {}
    for i, s in enumerate(steps):
        by_file.setdefault(s["path"], []).append(i)
    mark_line = {}
    for path, idx in by_file.items():
        full = os.path.join(root, path)
        if not os.path.isfile(full):
            # A new worktree has no submodule checked out, and prv's diff holds no submodule files.
            die(f"{path}: no such file at base, or a file inside a submodule, which cannot be a step")
        # Through a symlink the mark would land in another file than the note names.
        real = os.path.realpath(full)
        if real != os.path.join(os.path.realpath(root), path):
            die(f"{path}: goes through a symlink to {real}; step paths must name the file itself, "
                "inside the repository")
        # newline="" and surrogateescape: CRLF and non-UTF-8 bytes stay as they are.
        with open(full, encoding="utf-8", errors="surrogateescape", newline="") as fh:
            text = fh.read()
        rows = text.split("\n")
        count = len(rows) - 1 if rows[-1] == "" else len(rows)  # a final newline ends the last line
        for i in idx:
            s = steps[i]
            if not 1 <= s["line"] <= count:
                die(f"{path}:{s['line']}: past the end of the file ({count} lines)")
        # Bottom-up, so an insertion never moves a line still to be marked.
        for i in sorted(idx, key=lambda i: steps[i]["line"], reverse=True):
            s = steps[i]
            target = rows[s["line"] - 1]
            indent = target[:len(target) - len(target.lstrip(" \t"))]
            label = f" {s['label']}" if s.get("label") else ""
            eol = "\r" if target.endswith("\r") else ""
            rows.insert(s["line"] - 1, f"{indent}{comment_prefix(path, s)} WALKTHROUGH{label}: {s.get('marker', '')}".rstrip() + eol)
        with open(full, "w", encoding="utf-8", errors="surrogateescape", newline="") as fh:
            fh.write("\n".join(rows))
        # A mark lands at its target's old line, pushed down by the marks above it.
        for i in idx:
            above = sum(1 for j in idx if steps[j]["line"] < steps[i]["line"])
            mark_line[i] = steps[i]["line"] + above
    return mark_line


def prv_bin(args):
    # Absolute: prv runs with cwd set to the worktree.
    return os.path.abspath(args.prv) if args.prv and os.sep in args.prv else args.prv or "prv"


def check_steps(steps):
    """Spec checks that need no checkout, so a bad spec fails before the worktree exists."""
    for s in steps:
        if not isinstance(s, dict) or not isinstance(s.get("path"), str) or type(s.get("line")) is not int:
            die(f"every step needs path and an integer line: {s}")
        # Normalized, so ./a and a are one file and the note path matches the diff.
        p = posixpath.normpath(s["path"])
        if os.path.isabs(p) or p == ".." or p.startswith("../"):
            die(f"{s['path']}: step paths are relative to the repository root")
        s["path"] = p
        if any(c in str(s.get(k, "")) for k in ("marker", "label") for c in "\r\n"):
            die(f"{p}:{s['line']}: marker and label must be one line")
    seen = set()
    for s in steps:
        if (s["path"], s["line"]) in seen:
            die(f"{s['path']}:{s['line']}: two steps on one line; merge them into one step")
        seen.add((s["path"], s["line"]))


def branch_exists(name):
    return subprocess.run(["git", "rev-parse", "--verify", "-q", f"refs/heads/{name}"],
                          capture_output=True).returncode == 0


def rollback(wt, name):
    """Removes the worktree and branch this run created."""
    # A failed `worktree add` removes its folder itself, and makes no branch for an invalid name.
    ok = (subprocess.run(["git", "worktree", "remove", "--force", wt], capture_output=True).returncode == 0
          or not os.path.lexists(wt))
    ok = (subprocess.run(["git", "branch", "-D", name], capture_output=True).returncode == 0
          or not branch_exists(name)) and ok
    print(f"walkthrough: {'removed' if ok else 'could not remove'} the half-built worktree and branch {name}",
          file=sys.stderr)


def create(args):
    with open(args.spec, encoding="utf-8") as fh:
        spec = json.load(fh)
    name = spec.get("name") or die("spec needs a name")
    steps = spec.get("steps") or die("spec needs steps")
    check_steps(steps)
    spec_dir = os.path.dirname(os.path.abspath(args.spec))
    top = git("rev-parse", "--show-toplevel")
    base = git("rev-parse", "--verify", f"{spec.get('base', 'HEAD')}^{{commit}}")
    show_from = git("rev-parse", "--verify", f"{spec.get('show_from', base)}^{{commit}}")
    wt = os.path.abspath(spec.get("dir") or os.path.join(top, "..", name))
    if os.path.exists(wt):
        die(f"{wt} exists; run `walkthrough.py clean {name}` or pick another name")

    # Checked first, so the rollback of a failed add never deletes a branch this run did not create.
    if branch_exists(name):
        die(f"branch {name} exists; run `walkthrough.py clean {name}` or pick another name")
    try:
        # Inside the try: a failed checkout (a smudge filter) leaves the new branch behind.
        git("worktree", "add", "-q", "-b", name, wt, base)
        for p in spec.get("patches", []):
            git("apply", os.path.join(spec_dir, p), cwd=wt)
        marks = insert_marks(wt, steps)
        git("add", "-A", cwd=wt)
        git("-c", "user.name=walkthrough", "-c", "user.email=walkthrough@localhost",
            "commit", "-q", "--no-verify", "--no-gpg-sign", "-m", f"WALKTHROUGH: {name} (scratch, not for any PR)", cwd=wt)
    except BaseException:
        rollback(wt, name)
        raise
    head = git("rev-parse", "HEAD", cwd=wt)
    retry = f"fix it, then `walkthrough.py clean {name}` and create again"

    notes = {
        "summary": spec.get("summary", ""),
        "commits": [{"sha": head, "summary": "Walkthrough marks only. Not for any PR."}],
        "notes": [{"path": s["path"], "line": marks[i], "side": "new",
                   "text": (f"**{s['label']}.** " if s.get("label") else "") + s.get("note", s.get("marker", ""))}
                  for i, s in enumerate(steps)],
    }
    git_dir = git("rev-parse", "--absolute-git-dir", cwd=wt)
    os.makedirs(os.path.join(git_dir, "prv"), exist_ok=True)
    notes_path = os.path.join(git_dir, "prv", "walkthrough-notes.json")
    with open(notes_path, "w", encoding="utf-8") as fh:
        json.dump(notes, fh, indent=1)
    try:
        r = subprocess.run([prv_bin(args), "explain", "--import", notes_path, f"{show_from}..HEAD"],
                           cwd=wt, text=True, capture_output=True)
    except OSError as e:
        die(f"cannot run prv ({e}); {retry}")
    print((r.stdout + r.stderr).strip())
    if r.returncode != 0:
        die(f"prv explain --import failed; {retry}")

    print(f"walkthrough: worktree {wt}, branch {name}, commit {head[:10]}")
    for i, s in enumerate(steps):
        print(f"  {s.get('label', '-'):>4}  {s['path']}:{marks[i]}")
    if args.serve:
        serve(args, wt, git_dir, show_from, retry)
    else:
        print(f"walkthrough: serve it with: cd {shlex.quote(wt)} && {shlex.quote(prv_bin(args))} "
              f"--no-github --replace {show_from[:12]}")


def serve(args, wt, git_dir, show_from, retry):
    log = os.path.join(git_dir, "prv", "walkthrough-serve.log")
    # Owner-only: the log gets the URL with its token, as prv's own server.json does.
    fd = os.open(log, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    os.fchmod(fd, 0o600)
    with os.fdopen(fd, "w") as out:
        try:
            proc = subprocess.Popen([prv_bin(args), "--no-github", "--replace", show_from], cwd=wt,
                                    stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT,
                                    start_new_session=True)
        except OSError as e:
            die(f"cannot run prv ({e}); {retry}")
    for _ in range(60):
        time.sleep(0.5)
        with open(log) as fh:
            for line in fh:
                if "open http" in line:
                    print(line.strip())
                    print(f"walkthrough: jump with: cd {shlex.quote(wt)} && {shlex.quote(prv_bin(args))} goto PATH:LINE")
                    return
        if proc.poll() is not None:
            die(f"prv exited with {proc.returncode}; see {log}")
    die(f"prv printed no URL in 30 s; see {log}")


def lock_pid(path):
    """Pid holding the flock on path, from /proc/locks, as prv's lock_holder() reads it; None if none.
    0 is a holder this script cannot name: outside this pid namespace, or no pid in the lock file."""
    try:
        st = os.stat(path)
    except OSError:
        return None
    try:
        key = f"{os.major(st.st_dev):02x}:{os.minor(st.st_dev):02x}:{st.st_ino}"
        with open("/proc/locks") as fh:
            for line in fh:
                f = line.split()
                if len(f) >= 6 and f[1] == "FLOCK" and f[5] == key:
                    return int(f[4])
    except (OSError, ValueError):
        pass
    # No /proc/locks (macOS), or a device id there that differs from stat's (btrfs): the pid prv wrote
    # into the file is the holder's only while the lock is held.
    try:
        with open(path) as fh:
            try:
                fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return None
            except BlockingIOError:
                return max(int(fh.read().strip() or 0), 0)
    except (OSError, ValueError):
        return 0


def stop_prv(git_dir):
    """Stops the prv serving the worktree: the process holding its instance lock, if ps names it prv.
    server.json's pid alone may be stale and reused by another process."""
    pid = lock_pid(os.path.join(git_dir, "prv", "lock"))
    if pid is None:
        return
    if pid == 0:
        die(f"cannot tell which process holds the prv lock of {git_dir}; stop it, then run clean again")
    cmd = subprocess.run(["ps", "-ww", "-o", "command=", "-p", str(pid)], text=True, capture_output=True).stdout
    if not re.search(r"(^|[/\s])prv(\.py)?(\s|$)", cmd):
        die(f"pid {pid} holds the prv lock of {git_dir} but is not prv ({cmd.strip()}); not touching it")
    os.kill(pid, signal.SIGTERM)
    # prv saves its threads under the git dir as it stops; remove that dir only after it exits.
    for _ in range(150):
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            print(f"walkthrough: stopped prv pid {pid}")
            return
        time.sleep(0.1)
    die(f"prv pid {pid} did not exit in 15 s; stop it, then run clean again")


def clean(args):
    top = git("rev-parse", "--show-toplevel")
    ref = f"refs/heads/{args.name}"
    if not branch_exists(args.name):
        die(f"no branch {args.name}")
    # Only a branch create made: clean force-removes the worktree and deletes the branch.
    if not git("log", "-1", "--format=%s", ref).startswith(f"WALKTHROUGH: {args.name} "):
        die(f"{args.name} is not a walkthrough branch (its tip is not a WALKTHROUGH commit); "
            f"remove it by hand with `git worktree remove` and `git branch -D` if you mean it")
    wt = None
    trees = [dict(l.split(" ", 1) for l in block.splitlines() if " " in l)
             for block in git("worktree", "list", "--porcelain").split("\n\n")]
    for fields in trees:
        if fields.get("branch") == ref:
            wt = fields["worktree"]
    if wt:
        if os.path.realpath(wt) == os.path.realpath(top):
            die("run clean from another checkout of the repository, not from the walkthrough itself")
        if os.path.isdir(wt):  # a worktree deleted by hand has no prv left to stop
            git_dir = git("rev-parse", "--absolute-git-dir", cwd=wt)
            stop_prv(git_dir)
            # prv checks out a thread's commit in a worktree under the git dir, kept after prv stops;
            # removing the git dir alone would leave those registered.
            inside = os.path.realpath(git_dir) + os.sep
            for fields in trees:
                if "worktree" in fields and os.path.realpath(fields["worktree"]).startswith(inside):
                    git("worktree", "remove", "--force", "--force", fields["worktree"])
        git("worktree", "remove", "--force", wt)
        print(f"walkthrough: removed worktree {wt}")
    git("branch", "-D", args.name)
    print(f"walkthrough: deleted branch {args.name}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("create", help="build the worktree, the marks and the notes")
    c.add_argument("spec")
    c.add_argument("--serve", action="store_true", help="also start prv on it and print the URL")
    c.add_argument("--prv", help="prv executable (default: prv on PATH)")
    k = sub.add_parser("clean", help="stop its prv, remove the worktree and the branch")
    k.add_argument("name")
    args = ap.parse_args()
    create(args) if args.cmd == "create" else clean(args)


if __name__ == "__main__":
    main()
