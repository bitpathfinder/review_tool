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

Links in the summary and the notes: "mark N", where N is a step's label, becomes
[mark N](#goto=PATH:LINE&view=all) with the mark's line in the walkthrough commit. A path:line
or path:line-end, bare or alone in inline code, counts lines like the steps do; when it names one
file of the repository it becomes a link the same way, with its numbers shifted past the marks
in that file.
&view=all keeps them on the walkthrough commit's lines in any view. Hand-written #goto= links are
kept as written, so they need the walkthrough commit's numbers. A top-level fenced block with no
language holding "[N]" (not an index such as buf[1]), "mark N" or such a place becomes an HTML
<pre> block with those links and its other text unchanged; blocks with a language, blocks in
lists or quotes, and other inline code are left alone.
A label used by two steps is not linked, nor is a file name matching several
files (write the full path); the script warns.
Each note also gets a link to the previous step's mark at its top and one to the next step's at
its end, in the order of "steps": "mark N" with an arrow, or "step N" for a step without a label.
A step with no label and an empty note (prv drops the note) is skipped.
"""
import argparse
import fcntl
import html
import json
import os
import posixpath
import re
import shlex
import signal
import subprocess
import sys
import time
import urllib.parse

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


# Also inside list items and block quotes, nested in any order ("- > ```"), at any indent: a fence taken for
# one only leaves text unlinked.
FENCE_RE = re.compile(r"^(?:[ \t]*(?:>|(?:[-*+]|\d{1,9}[.)])[ \t]))*[ \t]*(`{3,}|~{3,})")
# Rows that start a block (list items, headings, table rows) and rows that are one whole block (headings,
# table rows): a paragraph ends there, so a stray backtick does not pair with one in the next block.
BLOCK_RE = re.compile(r"[ \t]*(?:(?:[-*+]|\d{1,9}[.)])(?:[ \t]|$)|#{1,6}(?:[ \t]|$)|\|)")
ONE_ROW_RE = re.compile(r"[ \t]*(?:#{1,6}(?:[ \t]|$)|\|)")
# For indented code, which inside a quote or a list item counts from the quote's or the item's text.
QUOTE_RE = re.compile(r"(?: {0,3}>[ ]?)*")
ITEM_RE = re.compile(r" *(?:[-*+]|(\d{1,9})[.)])( +|$)")
HEADING_RE = re.compile(r" {0,3}#{1,6}(?: |$)")
THEMATIC_RE = re.compile(r" {0,3}([-*_])(?: *\1){2,} *$")
# Left as they are: code spans (group 1 the backticks, 2 the content), links and images, autolinks, URLs.
INLINE_RE = re.compile(r"(`+)(.+?)(?<!`)\1(?!`)|!?\[[^\]]*\]\([^)]*\)|<[^>\s]+>|\b[A-Za-z][\w+.-]*://\S+", re.S)
# The places prv's page links (PLACE_TEXT_RE in prv.py), with the lines its parseGoto takes.
PLACE = r"(?<![\w/.-])((?:[\w.+-]+/)*[\w+-][\w.+-]*\.[A-Za-z]\w{0,9}):([1-9]\d{0,8})(?:-([1-9]\d{0,8}))?(?![\w-])"
PLACE_RE = re.compile(PLACE)


def goto_href(path, line, end):
    # Percent-encoded where a markdown link or the page's parseGoto would cut or change the path;
    # surrogateescape: git ls-files gives a file name that is not UTF-8 that way; the page cannot open its link.
    path = urllib.parse.quote(path.encode("utf-8", "surrogateescape"), safe="/._-~")
    return (f"#goto={path}:{line}{f'-{end}' if end > line else ''}"
            "&view=all")


def step_nav(steps, marks, prev, nxt):
    """(link to step prev's mark, link to step nxt's), "" for None: the reader walks the steps from the notes."""
    def link(j, text):
        return f"[{text}]({goto_href(steps[j]['path'], marks[j], marks[j])})"

    def name(j):
        label = steps[j].get("label")
        # Every ASCII punctuation escaped: a backtick or "]" breaks the link, "<b>" would be HTML.
        return "mark " + re.sub(r"([!-/:-@\[-`{-~])", r"\\\1", str(label)) if label else f"step {j + 1}"

    return (link(prev, f"← {name(prev)}") if prev is not None else "",
            link(nxt, f"{name(nxt)} →") if nxt is not None else "")


class Linker:
    """Turns "mark N" and base path:line references into links to the walkthrough commit's lines."""

    def __init__(self, steps, marks, files):
        self.files = files
        self.targets = {}  # path -> the base lines marked in it
        for s in steps:
            self.targets.setdefault(s["path"], []).append(s["line"])
        labels = [str(s["label"]) for s in steps if s.get("label")]
        twice = sorted({l for l in labels if labels.count(l) > 1})
        if twice:
            warn(f"labels used by more than one step are not linked: {', '.join(twice)}")
        self.marks = {str(s["label"]): (s["path"], marks[i]) for i, s in enumerate(steps)
                      if s.get("label") and str(s["label"]) not in twice}
        alt = "|".join(re.escape(l) for l in sorted(self.marks, key=len, reverse=True))
        # Without labels, two groups that never match keep the place's groups at 3-5.
        # Not across a line break: "mark\n1. item" is the end of a paragraph and a list.
        mark = rf"(?<![\w-])((?i:mark)[ \t]+({alt}))(?![\w-]|\.\w)" if alt else r"(?!)(.)(.)"
        self.text_re = re.compile(f"{mark}|{PLACE}")
        # In a plain code block, such as a call path, also "[N]", but not an index such as buf[1]:
        # groups 1, then mark 2-3 and place 4-6.
        self.pre_re = re.compile(rf"(?<![\w)\]])\[({alt})\]|{mark}|{PLACE}" if alt else rf"(?!)(.)|{mark}|{PLACE}")

    def resolve(self, path):
        """The one repository file path names, as prv's place_paths finds it; None for none or several."""
        path = path[2:] if path.startswith("./") else path
        hits = [path] if path in self.files else [f for f in self.files if f.endswith("/" + path)]
        if len(hits) == 1:
            return hits[0]
        if any(h in self.targets for h in hits):
            # The page would offer the files at the unshifted line.
            warn(f"{path} names {len(hits)} files, one with marks; not linked: write its full path")
        return None

    def shift(self, line, path):
        return line + sum(1 for t in self.targets.get(path, ()) if t <= line)

    def place(self, m):
        """(link text, href) for a place match, or None when it names no one repository file."""
        full = self.resolve(m[1])
        if not full:
            return None
        line = self.shift(int(m[2]), full)
        end = self.shift(int(m[3]), full) if m[3] else line
        return f"{m[1]}:{line}" + (f"-{end}" if m[3] else ""), goto_href(full, line, max(end, line))

    def text(self, s):
        def one(m):
            if m[1]:
                path, line = self.marks[m[2]]
                return f"[{m[1]}]({goto_href(path, line, line)})"
            p = self.place(m.group(3, 3, 4, 5))
            return f"[{p[0]}]({p[1]})" if p else m[0]
        return self.text_re.sub(one, s)

    def line(self, s):
        out, at = [], 0
        for m in INLINE_RE.finditer(s):
            out.append(self.text(s[at:m.start()]))
            tok, at = m[0], m.end()
            pm = m[1] and PLACE_RE.fullmatch(m[2].strip())
            p = pm and self.place(pm.group(0, 1, 2, 3))
            out.append(f"[{m[1]}{p[0]}{m[1]}]({p[1]})" if p else tok)
        out.append(self.text(s[at:]))
        return "".join(out)

    def pre(self, rows):
        """A plain fenced block as an HTML <pre> whose mark references and places are links; as it was without any."""
        # As marked shows a ``` block indented by N: a row indented by N or more loses N, others stay.
        # marked first turns each leading tab into 4 spaces.
        tabs = [re.sub(r"^( *)(\t+)", lambda t: t[1] + "    " * len(t[2]), r) for r in rows]
        ind = len(tabs[0]) - len(tabs[0].lstrip()) if tabs[0].lstrip().startswith("`") else 0
        body, out, at = "\n".join(r[ind:] if len(r) - len(r.lstrip()) >= ind else r for r in tabs[1:-1]), [], 0
        for m in self.pre_re.finditer(body):
            if m[1] or m[2]:
                path, line = self.marks[m[1] or m[3]]
                text, href = m[0], goto_href(path, line, line)
            else:
                p = self.place(m.group(4, 4, 5, 6))
                if not p:
                    continue
                text, href = p
            out.append(html.escape(body[at:m.start()], quote=False))
            out.append(f'<a href="{html.escape(href)}">{html.escape(text, quote=False)}</a>')
            at = m.end()
        if not out:
            return "\n".join(rows)
        # Markdown passes a <pre> block through as it is, blank lines too, up to the row holding </pre>.
        return "<pre><code>" + "".join(out) + html.escape(body[at:], quote=False) + "\n</code></pre>"

    def markdown(self, md, close=False):
        """md with its links. close: end a top-level fence left open, so text appended after it is not code."""
        out, para, fence, prev, block = [], [], None, "", None  # block: the rows of a plain top-level fence
        # Open list items as (quote depth, column of their text); whether the last row was paragraph text.
        items, in_para, prev_depth = [], False, 0

        def flush():
            # A paragraph at once: a code span or link text may wrap across its lines.
            if para:
                out.append(self.line("\n".join(para)))
                para.clear()

        for row in md.split("\n"):
            f = FENCE_RE.match(row)
            col = f and len(row[:f.start(1)].expandtabs(4))
            q = QUOTE_RE.match(row)
            depth, body = row[:q.end()].count(">"), row[q.end():].expandtabs(4)
            if fence:
                # A closer indented 4 more than its opener is the block's code, as in a fence about markdown.
                # A top-level block closes only as marked closes one: at most 3 spaces in front, and no quote
                # or list marker. A converted block drops its closer row, and close= appends one.
                # As in marked, "```~" closes and "```<tab>" does not: only ` and ~, then spaces, may follow.
                if (f and f[1][0] == fence[0][0] and len(f[1]) >= len(fence[0]) and col - fence[1] < 4
                        and re.fullmatch(r"[~`]* *\r?", row[f.end():])
                        and (not fence[2] or col <= 3 and not row[:f.start(1)].strip())):
                    fence = None
                if block is None:
                    out.append(row)
                else:
                    block.append(row)
                    if not fence:
                        pre = self.pre(block)
                        if pre.startswith("<pre>") and out and out[-1].strip():
                            out.append("")  # marked takes a <pre> row right after a list item into the item
                        out.append(pre)
                        block = None
                prev, prev_depth = row, depth
                continue
            opener = f and (f[1][0] == "~" or "`" not in row[f.end():])  # ```x``` is inline code
            indent, blank, item = len(body) - len(body.lstrip(" ")), not body.strip(), None
            # 4 columns past the text's start a ``` row is indented code or a paragraph's row, not an opener;
            # checked again below for the items the row ends. The items of a deeper quote do not count.
            near = next((it for it in reversed(items) if it[0] <= depth), None)
            opener = opener and indent < (near[1] if near and near[0] == depth else 0) + 4
            if not blank:
                # An ordered list that does not start at 1 cannot interrupt a paragraph.
                item = not THEMATIC_RE.match(body) and ITEM_RE.match(body)
                if item and item[1] and in_para and not items and int(item[1]) != 1:
                    item = None
                # A row left of an item's text ends the item, unless it continues a paragraph lazily.
                if not in_para or item or opener or HEADING_RE.match(body) or THEMATIC_RE.match(body) or depth > prev_depth:
                    while items and (items[-1][0] > depth or items[-1][0] == depth and indent < items[-1][1]):
                        items.pop()
            base = items[-1][1] if items and items[-1][0] == depth else 0
            opener = opener and indent < base + 4
            # Indented code cannot interrupt a paragraph.
            code = not blank and not opener and indent >= base + 4 and not in_para
            if item and not code:
                # The text starts 1-4 spaces past the marker; with more, or none, one space past it.
                gap = len(item[2])
                items.append((depth, item.end(2) - gap + (gap if 1 <= gap <= 4 and item.end() < len(body) else 1)))
            in_para = not (blank or code or opener or HEADING_RE.match(body) or THEMATIC_RE.match(body))
            prev_depth = depth
            if opener:
                flush()
                # Third: outside lists and quotes, where a closer at column 0 ends it; elsewhere it would open one.
                fence = (f[1], col, depth == 0 and not items and col <= 3)
                # Only outside lists and quotes, and with no language: a block with one is code to read as it is.
                if fence[2] and not row[f.end():].strip():
                    block = [row]
                else:
                    out.append(row)
            elif code or blank:
                flush()
                out.append(row)
            else:
                # A quote starts a block; a plain row after a quoted one continues the quote's paragraph.
                if (BLOCK_RE.match(row) or ONE_ROW_RE.match(prev)
                        or row.lstrip().startswith(">") and not prev.lstrip().startswith(">")):
                    flush()
                para.append(row)
            prev = row
        flush()
        out.extend(block or [])  # a fence never closed stays as it is
        if close and fence and fence[2]:
            out.append(fence[0])
        return "\n".join(out)


def warn(msg):
    print(f"walkthrough: {msg}", file=sys.stderr)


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

    # Bytes: text=True would stop at a file name that is not UTF-8.
    r = subprocess.run(["git", "ls-files", "-z"], cwd=wt, capture_output=True)
    if r.returncode != 0:
        die(f"git ls-files failed: {r.stderr.decode('utf-8', 'replace').strip()}; {retry}")
    linker = Linker(steps, marks, set(r.stdout.decode("utf-8", "surrogateescape").split("\0")) - {""})
    # A summary that is not a string goes to prv as it is, as before links (prv drops it).
    link = lambda t: linker.markdown(t) if isinstance(t, str) else t
    # Linked with its label: "**1.** - x" is a paragraph, not the list the note alone starts.
    texts = [linker.markdown((f"**{s['label']}.** " if s.get("label") else "") + s.get("note", s.get("marker", "")),
                             close=True) for s in steps]
    # prv drops an empty note, so it gets no links and its neighbours link past it: no step ends the walk.
    shown = [i for i, t in enumerate(texts) if t.strip()]
    for k, i in enumerate(shown):
        prev, nxt = step_nav(steps, marks, shown[k - 1] if k else None, shown[k + 1] if k + 1 < len(shown) else None)
        texts[i] = "\n\n".join(x for x in (prev, texts[i], nxt) if x)

    notes = {
        "summary": link(spec.get("summary", "")),
        "commits": [{"sha": head, "summary": "Walkthrough marks only. Not for any PR."}],
        "notes": [{"path": s["path"], "line": marks[i], "side": "new", "text": texts[i]}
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
