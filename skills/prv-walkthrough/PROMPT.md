# prv walkthrough without the skill

Paste the text below into a Claude Code session and fill in the first two lines.
It needs prv (github.com/bitpathfinder/review_tool) and git; no skill or script.

```text
Build a prv walkthrough that answers: <QUESTION, e.g. "what happens from the moment a request arrives until its reply is sent", or "why does reviewer X say this change breaks Y">
Code: <this checkout | PR #NNNN (run `prv new_review --no-explain NNNN` first, in the background since it keeps serving, and work in PR_NNNN/<repo name>)>

Background: prv (my local review UI) shows review notes only on lines inside the diff it serves.
So the walkthrough is a scratch commit that adds a one-line comment ("mark") above each line to
explain, and every mark carries a prv note. Do all of it in a new git worktree; never edit my
checkout, never push or build the scratch branch.

1. Read the code and pick 3-10 places in the order a reader should see them. For each: file,
   line, a one-line mark, and a note of 2-5 sentences in markdown that says what the line does,
   why it matters for the question, and which step comes next. Use a small ASCII diagram in a
   code block when the point is a sequence or a memory layout. Say which claims you tested and
   which come from reading the code. If a test is the evidence and it is not in the tree, write
   it in the worktree (step 2) before inserting the marks, and include it in the scratch commit.

2. `git worktree add -b <name> ../<name> <base>` (base = the commit to explain, usually HEAD).

3. Insert the marks in the worktree, one line each, above the target line, with the target's
   indentation and the file's comment syntax: `// WALKTHROUGH <N>: <mark>`. Insert from the
   bottom of each file upwards, so the target lines you still have to mark do not move.
   After all insertions, a mark's line = its target's original line + the number of marks
   inserted above it in the same file. Check every mark with `sed -n 'Lp' FILE`.

4. Commit everything in the worktree (new test files too) with a throwaway identity:
   `git add -A && git -c user.name=walkthrough -c user.email=walkthrough@localhost commit --no-verify --no-gpg-sign -m "WALKTHROUGH: <name> (scratch)"`

5. Write the notes file outside the repository, in this format (see `prv explain -h`):
   {"summary": "the question and the short answer, markdown",
    "commits": [{"sha": "<scratch commit sha>", "summary": "Walkthrough marks only. Not for any PR."}],
    "notes":   [{"path": "<file>", "line": <MARK's line>, "side": "new", "text": "**N.** <note>"}]}
   In the texts, write a reference to another step as `[mark N](#goto=<file>:<its mark's line>&view=all)`,
   and a place as `[file:line](#goto=<file>:<line>&view=all)`, its line shifted past the marks above it in
   that file, so the reader can click it in any commit's view. Start each note but the first with
   `[← mark N-1](#goto=<file>:<its mark's line>&view=all)` and a blank line, and end each but the last
   with a blank line and `[mark N+1 →](#goto=...)` the same way, so the reader can step through.
   Import it from the worktree: `prv explain --import NOTES.json <base>..HEAD`.
   It must report as many notes as steps; fewer means a wrong line, so fix it and import again.

6. Serve it from the worktree, detached, with an owner-only log (the URL in it carries the token):
   `(umask 077; setsid nohup prv --no-github --replace <base> > <scratch dir>/prv.log 2>&1 < /dev/null &)`
   Give me the URL from the log. Then show me step 1 with `cd <worktree> && prv goto <file>:<mark line>`
   (outside the worktree `prv goto` steers another prv, or none) and explain the steps one by
   one, using `prv goto` for each, with the mark lines (not the original lines).

7. When I say I'm done: stop that prv (its pid is in `$(git rev-parse --absolute-git-dir)/prv/server.json`
   in the worktree; before killing, check that `ps -ww -p PID` names prv and `readlink /proc/PID/cwd`
   is the worktree's `pwd -P`, since a stale pid may now be another prv) and wait until it exits. Then,
   from my checkout, `git worktree remove --force --force` each `git worktree list` entry under the
   walkthrough's git dir (prv's thread checkouts), then `git worktree remove --force ../<name>` and
   `git branch -D <name>`.
```
