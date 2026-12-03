---
name: prv-walkthrough
description: Build a guided code walkthrough in prv - numbered marks on the lines that matter, each with a markdown note, served as a prv page the reader steps through. Use when someone asks to "walk me through", "show me in prv where X happens", or to explain a code path, a review question or a PR to another person, including code the PR diff does not touch.
user-invocable: true
---

# prv walkthrough

prv shows review notes only on lines inside the diff it serves. A walkthrough makes the
lines you want to explain part of a diff: a scratch worktree gets one commit that adds a
one-line `WALKTHROUGH N: ...` comment above each line, and each comment carries a prv note.
The script `walkthrough.py`, next to this file, does the bookkeeping: worktree, marks,
line shifts, notes JSON, `prv explain --import`, and serving.

Requirements: `prv` on PATH (github.com/bitpathfinder/review_tool, `./install.sh`), git, python3.

## 1. Get a checkout of the code

- A PR: `prv new_review --no-explain <PR>` clones it to `PR_<N>/<repo name>` at the PR head and
  serves it until stopped, so start it in the background (without `--no-explain` it also starts a
  paid explain job). Stop that prv once the clone is there if you do not need it; the walkthrough
  gets its own.
- Your own branch: any checkout. The walkthrough never touches it: it works in a new
  worktree next to it.

## 2. Plan the story

Read the code first. Pick 3-10 places, in the order a reader should see them, and for each
one write down the file, the line, a one-line mark and a note. Good notes:

- say what the line does and why it matters for the question, in 2-5 sentences;
- name the next step ("hands the request to `dispatch()`, mark 4"); "mark N", `path:line` and
  `dispatch()` become links on the page (step 3);
- put a small ASCII diagram in a code block when the point is a sequence or a memory layout;
  for a call path, use a fence with no language and put `[N]` after a line to point at mark N;
- separate what was tested from what was read in the code.

A step on a line the reader should not miss, but that needs no comment, still gets a note:
the note is the walkthrough; the mark only gives it an anchor.

If evidence is a test that is not in the tree, save it as a patch and list it in
`patches`; its lines can then be steps too.

## 3. Write the spec

Save it outside the repository (a scratch directory):

```json
{
  "name": "request-path-walkthrough",
  "base": "HEAD",
  "summary": "What question this walkthrough answers, and the answer in one paragraph.",
  "patches": ["/abs/path/extra-test.patch"],
  "steps": [
    {"path": "src/server.cc", "line": 120, "label": "1",
     "marker": "the request enters here",
     "note": "**Entry.** `handle()` parses the request and ... Next: mark 2."},
    {"path": "src/server.cc", "line": 245, "label": "2",
     "marker": "the reply is sent",
     "note": "**Reply.** ..."}
  ]
}
```

- `path` is relative to the repository root. A file inside a submodule cannot be a step: the
  walkthrough's diff holds none of them. `line` is 1-based and counts the file at `base`
  with the patches applied. Check each with `sed -n 'Lp' FILE` (or `git show base:FILE | sed -n 'Lp'`
  for a file no patch changes) before running.
- A relative `patches` entry is relative to the spec file's directory.
- One step per line. Two points about one line go into one note.
- `marker` and `label` must be one line. The note gets `**label.**` in front of it. A step with no `note`,
  `marker` or `label` gets an empty note, which prv drops.
- Links, in the summary and the notes: write "mark N" with a step's label, and `path:line` or
  `path:line-end` (bare, or alone in inline code) with the same line numbers as `line`. The script
  turns "mark N" into `[mark N](#goto=PATH:MARK_LINE&view=all)`, and a place naming one file of
  the repository into a link the same way, its numbers shifted past the marks above it in that
  file, so the page jumps to the code the note names in any commit's view. A fenced block with no
  language (a call path, a sketch) holding `[N]` (not an index such as `buf[1]`), "mark N" or such
  a place becomes an HTML `<pre>` block with the same links, its other text unchanged; there the
  page also links the functions it names. A block with a language (` ```cpp `), any block inside a
  list or a quote, other inline code and a hand-written `[text](#goto=...)` link stay as they are;
  such a link therefore needs the walkthrough commit's line numbers. Inline code naming a
  function, such as `dispatch()`, opens its definition on the page; a function links only when a
  file with marks (or the PR's diff, with `show_from`) defines it. A label used by two steps is
  not linked, and neither is a file name that matches several files; the script warns when one of
  them has marks. Write the full path then. Each note also gets "← mark N" on top and "mark N →" at
  its end, linking the previous and next steps in the order of `steps` (past a step with no label
  and an empty note, which prv drops), so do not write those yourself.
- `show_from` (optional): prv shows `show_from..HEAD` instead of `base..HEAD`. Set it to the
  PR's merge base to show the PR's own diff together with the marks.
- `comment` (optional, per step): the comment prefix, when the file type is not one the
  script knows (`//` by default, `#` for Python, shell, YAML, CMake, `--` for Lua and SQL).

## 4. Build and serve

From inside the repository (the script is in this skill's folder; under `$CLAUDE_CONFIG_DIR/skills/`
instead of `~/.claude/skills/` when that variable is set):

```
python3 ~/.claude/skills/prv-walkthrough/walkthrough.py create SPEC.json --serve
```

It prints the worktree, each mark's line in the scratch commit, and the prv URL. If `create`
fails before the commit (a bad line, a patch that does not apply), the script removes the
worktree and the branch again. `prv explain` must report as many notes as steps and none
dropped. A wrong `line` still gets its mark and note, on the wrong code: open each printed
`PATH:LINE` and check that the mark sits above the line you meant.

Give the reader the URL. To steer their page, run from the walkthrough worktree's top folder
(`prv goto` finds the prv serving the checkout it runs in, and PATH is relative to the current
folder): `prv goto PATH:LINE[-END]`, with the line numbers the script printed (the marks shift
the lines below them).

The URL is reachable by anyone on the network who has it (prv listens on all interfaces,
the token in the URL is the only guard). Share it only with the people the walkthrough is for.

## 5. Clean up

When the reader is done, from any other worktree of the same repository (the checkout you ran
`create` in works; a separate clone does not see the branch):

```
python3 ~/.claude/skills/prv-walkthrough/walkthrough.py clean NAME
```

It stops the walkthrough's prv (the process holding the worktree's prv lock), removes the
worktree and deletes the branch. It refuses a branch whose tip is not the script's
`WALKTHROUGH:` commit, so a mistyped name cannot remove real work.

## Rules

- Never push the walkthrough branch, and never build from it: it exists to be read.
- Do not edit the reader's or the PR's own checkout; everything goes into the worktree.
- If a note claims a behavior, back it by a test (a patch in `patches`) or say it comes
  from reading the code.

## For people without Claude

The same steps work by hand: write the spec (step 3), run `create --serve` (step 4), send
the URL, run `clean` (step 5). `walkthrough.py -h` prints the spec format.
