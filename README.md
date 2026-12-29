# prv: review pull requests locally, with Claude

`prv` serves a GitHub-like review page for a git checkout: the commits, the files and the diff of
a branch against its base. Select lines and ask Claude about them; Claude reads the whole checkout
to answer.

![prv on a pull request: commits, files, the AI and Qodo review summary and the call paths diagram](docs/overview.png)

- **Ask about lines.** Click a line number (shift-click for a range), type a question. The answer
  streams in, and the thread is saved in `<git-dir>/prv/threads.json`. **hide** on a thread shrinks
  it to a one-line header; **Hide threads** in the header shrinks every thread in the view.
  In a commit's view, **Whole PR** in the question box asks about the whole PR instead of the commit:
  Claude reads the PR's last commit and every commit in the range. On a line question the box is
  checked at first and then keeps its last setting; on **Ask about this view** it always starts unchecked.
- **Batch questions.** **Add to batch** in the question box saves the question instead of asking it. When
  you are done, **Process N questions** in the header asks them one at a time, in the order you added them;
  press it again to stop. An "Allow edits" question waits while another thread edits the working tree.
  The queue survives a restart.
- **Chat about the PR.** In "All changes", **Chat about this PR** starts a thread about the whole PR;
  Claude also gets the PR title, description and Jira keys. In a commit view the same button asks
  about that commit, or with **Whole PR** checked about the whole PR, with the same PR details.
- **Explanations.** A summary of the PR, and notes next to each hunk or, per commit, next to the
  lines they explain. The summaries start with why the PR and each commit are needed. Run from the
  page, or with `prv explain` (`prv explain --commits` for line notes).
  In "Uncommitted changes", **Generate line notes** writes line notes on the uncommitted changes; a file's
  notes hide once its changes differ from the ones annotated.
- **AI review.** A Claude review (Fable by default) that reports defects with a failure scenario. It
  also looks for problems with the design: what a crash or restart, a retry, concurrent operations or a
  partial failure does to the change. Each finding shows next to its lines. A finding without a line is
  listed in the **Review findings** card of "All changes". **Discuss** opens a thread about a finding.
  The review first reads the PR's review threads and comments from GitHub, and does not report a problem
  they already raise. It reports a problem that a thread claims is fixed, or whose thread is resolved or
  outdated, when the head still has it. When the reviewed head has commits that GitHub has not seen, the
  review reports a problem in code those commits changed. The **Review findings** card lists the problems
  the review left out, with their severity and a link to the thread or comment that raised each one. When
  the review leaves out a problem but names no open thread on current code and no comment that raises it,
  prv shows the problem as a finding. The card also shows how many threads and comments the review was
  checked against, and when prv read GitHub. The review skips the discussion of a closed or merged PR
  whose head differs from the reviewed head, such as the parent PR of a follow-up branch. The Qodo review
  does not get the discussion.
- **Advanced AI review.** Three Claude reviewers read the change in parallel, each on its own model, and
  an Opus run merges their findings. Every run asks for high effort; prv unsets `CLAUDE_CODE_EFFORT_LEVEL`
  for these runs, since Claude Code lets it override `--effort`. The **E2E Reviewer** (Opus) checks the
  solution end to end: the code, the commit messages, the PR description and the tests. The **Independent
  Inventor** (the latest Fable) works in three stages. It first gets only the problem: the PR title, its
  Jira links and the part of the PR description above a heading such as "Fix" or "Solution". Without such
  a heading it gets no description. When prv has not read the PR since it started, or the PR is a closed
  parent PR, it gets the commit subjects instead. It plans a solution in a worktree of the base commit,
  without git. That worktree lies in `~/.cache/prv/blind/` (`$XDG_CACHE_HOME/prv/blind/` when that
  variable is set), outside the repository. Read rules deny the plan and comparison runs the repository,
  its git dirs and Claude Code's transcripts, where the other reviewers' sessions hold the diff; Claude
  Code applies such rules to Grep and Glob on a best-effort basis. The Inventor then compares its plan
  with the PR description, and only then reads the commits, the code and the PR discussion. The **Code
  Inspector** (Sonnet) looks for code that re-implements existing helpers, and for shorter and clearer
  code. Each reviewer's last run gets the PR discussion as the AI review does. When the checkout is at the
  head with no tracked changes, the reviewers read it, with its submodules, and a Pull waits for the
  review. A commit or an edit of a tracked file there during the review fails each run that read the
  checkout meanwhile. Otherwise the reviewers read a worktree of the head, and a Pull does not wait. Each
  reviewer stops at $15 or 75 minutes; the Inventor's limit covers its three runs. The merge stops at $10
  or 20 minutes. A whole review costs about $55 at most. claude checks its budget only between turns, so a
  run can pass its limit a little. A reviewer past its limit fails and the merge uses the others. Each
  claude run's result is saved as it ends, in `<git-dir>/prv/advanced-runs/`. The PR text, the discussion
  and the PR summary that a review read are saved with its first saved or reused result, unless its GitHub
  read failed or reported an error. A rerun of the same commits uses those inputs again, even after new
  comments, and reuses the result of every run whose input is the same, so a crash, a Stop or a failed
  reviewer costs only the runs that did not end. A complete review deletes the saved results and inputs,
  so a rerun after it is fresh and reads the new comments. The merged findings show next to their lines.
  The **Review findings** card shows each reviewer's report, the problem the Inventor got first, the
  reviewers' findings that no merged finding includes, the reused runs and when the reused inputs were
  read. A confirm dialog names the models, the limits and the checkout rule first: a run usually takes 30
  to 90 minutes and costs several times more than the AI review. **Stop** ends every reviewer and keeps
  the findings of the reviewers that ended. A stopped run replaces only a stopped review, of any commits.
  A run with a failed reviewer or merge does not replace a complete review of the same commits: one that
  was not stopped and has no failed reviewer or merge. When one reviewer fails, the merge uses the others
  and the summary names the failed reviewer; when the merge fails, the card shows the reviewers' findings
  unmerged. Nothing is posted to GitHub.
- **Call paths.** Claude walks the callers of the changed code and lists call stacks from an entry point
  (a request handler, a timer, main, a test) down to each change, plus a diagram of the components the
  change touches. Each stack shows next to its changed lines. Click a frame or a diagram box to open its
  line: in the diff, or in a read-only source popup for a file the view does not change. **Map call
  paths** in "All changes" maps the whole range, in a commit view that commit; `prv callpaths`
  (`--commits` for each commit) does the same from the shell. Sonnet by default.
- **Qodo review.** Runs `qodo review` and shows its findings the same way, when the
  [qodo CLI](https://www.qodo.ai/) is installed.
- **GitHub.** Links to the PR and its Jira issues, and the PR's review comments under their lines,
  read with `gh`, in "All changes" and in each commit. Your own comments and replies go to GitHub as
  one review (below). Jira links point to `scylladb.atlassian.net`;
  `prv --jira-url https://<site>.atlassian.net/browse/` points them to another site.
- **PR status.** The ☰ menu in the header opens the PR's status: the checks of its head commit on
  GitHub, failed ones first with links to their details on GitHub or the CI, the merge state, labels,
  each reviewer's verdict, and the last comment of each bot on the PR, such as a CI report. The ☰
  turns red when a check failed and amber when this run could not read GitHub in full; github.json of
  an earlier run does not color it.
- **Changes since an earlier version.** After a rebase, an amend or a force-push, **Changes since…**
  shows what the author changed since a tip you pick, without the changes that came with the new base,
  and how each commit changed (below).
- **Claude sessions.** The side panel lists the Claude Code sessions behind the review, with the
  command that resumes each one (below).
- **Commit and push.** The "Uncommitted changes" view commits everything it shows, or amends the
  last commit. With `--allow-push`, **Push** sends HEAD to your own open PR's branch (below).
- **New review.** `prv new_review <PR>` checks a PR out (or brings an existing checkout up to date),
  with its submodules, and opens it. **Pull** in the header brings it up to date later.
- **One prv per checkout.** When another prv already serves the checkout, prv asks whether to stop it
  and serve here; `--replace` stops it without asking. `prv new_review` asks before it touches an
  existing checkout, so the update never moves files under a running prv. When the update of an
  existing checkout on branch `pr<N>` fails, for example on uncommitted changes, it serves the
  checkout as it is.
- **Unfold the code.** The buttons on a hunk's header show the hidden lines above it, as on GitHub:
  20 at a time (↑ next to the hunk, ↓ below the hunk before it), or the whole gap with **all N**, or
  with one button when 20 lines or fewer are hidden. A row under the last hunk shows the lines below it.
  **Whole file** in the file's header shows every line; **Changes only** goes back to the hunks.
- **Go to a definition.** Ctrl-click (Cmd-click on a Mac) a name in the code to jump to where the
  files of the view define or declare it, opening "Whole file" when needed. Several matches show a
  list, those in the clicked file first. **← Back** in the header (key `b`) returns to where you clicked.
  Found with [Universal Ctags](https://ctags.io/) (`ctags`). Ctrl-click works in the source popup too,
  but finds only definitions in the files of the view.
- Split or unified diff, whole-file view, light and dark themes. A **Viewed** box in each file's header,
  and after the last line of a file with textual changes, marks the file viewed and folds it. **↑**
  and **↓** in the header (keys `p` and `n`) jump to the previous or next change shown, across files
  and inside a whole file. Drag the edge of the side panel or of the notes column to change that
  panel's width; a double-click on the edge restores the default.

## Screenshots

A finding from the AI review next to the lines it is about, and a GitHub review comment under its line:

![An AI review finding beside the diff](docs/finding.png)

A question about selected lines, with Claude's answer in the thread:

![A question about lines and Claude's answer](docs/question.png)

Line notes beside one commit's diff (`prv explain --commits`):

![Notes next to the lines they explain](docs/line-notes.png)

Call paths (**Map call paths**): the components a change touches, and a call stack beside the changed
lines it ends at. Each frame opens its line:

![The call paths card with its component diagram](docs/callpaths.png)
![A call stack beside the changed lines it ends at](docs/callpath-note.png)

The commit card in "Uncommitted changes":

![Commit or amend from the page](docs/commit.png)

## Requirements

- Linux (macOS should work but is untested), Python 3.9 or newer (standard library only), git.
  "Changes since…" needs git 2.40 or newer. Tested on Fedora 43, Debian 12 (git 2.39) and Ubuntu 22.04 (git 2.34).
- [Claude Code](https://docs.claude.com/en/docs/claude-code) (`claude` on PATH, logged in) for
  questions, explanations and the AI review.
- [Universal Ctags](https://ctags.io/) with JSON output (`ctags`) for go to definition.
- Optional: [GitHub CLI](https://cli.github.com/) (`gh`, logged in) for PR links, review comments
  and `prv new_review`; the qodo CLI for the Qodo review.
- git-lfs is not needed: without it, `prv new_review` checks LFS files out as their pointer files.
- For `--with-ai-console`: the openssl command.

## Install on a new machine

1. Install the dependencies: git, Python 3.9 or newer, Universal Ctags, the GitHub CLI and Claude Code.

   ```sh
   # Debian, Ubuntu
   sudo apt-get update && sudo apt-get install -y git python3 universal-ctags gh curl
   # Fedora
   sudo dnf install -y git python3 ctags gh curl
   # Arch
   sudo pacman -S --needed git python ctags github-cli curl
   # openSUSE
   sudo zypper install git python3 ctags gh curl
   # macOS
   brew install git python universal-ctags gh

   # Claude Code, into your home folder (no sudo)
   curl -fsSL https://claude.ai/install.sh | bash
   ```

   Only git is needed for the next step: `./install.sh` installs whatever is still missing.
2. Clone prv and install it:

   ```sh
   git clone https://github.com/bitpathfinder/review_tool.git
   cd review_tool
   ./install.sh
   ```
3. If install.sh says `~/.local/bin` is not on PATH, add it to your shell profile and open a new shell:
   `echo 'export PATH="$HOME/.local/bin:$PATH"' >> ~/.bashrc`.
4. Log in once: `gh auth login` for GitHub, then `claude` for Claude Code.
5. Review a PR. Any folder works; prv creates `PR_<N>/<repository name>` in it:

   ```sh
   mkdir -p ~/work && cd ~/work
   prv new_review 12345          # --repo OWNER/NAME for another repository
   ```

   prv prints a URL: open it. The first clone of scylladb from GitHub, with its submodules, took
   50 s in a test on a fast connection. A local scylladb clone and git-lfs are not needed.

## Upgrade

```sh
cd review_tool
git pull
./install.sh --no-deps
```

`./install.sh` copies prv, so a pull alone does not change the installed one; with `--dev`, the pull
is enough, except once: a `--dev` install made before the walkthrough skill existed needs
`./install.sh --dev --no-deps` again to link the skill.
The saved `--reference` and `--repo` stay. A running prv keeps the old code: run
`prv new_review <N>` (or `prv`) again where it runs, answer `y` to stop the old one, and open the new
URL. Threads, explanations, reviews and pending GitHub comments carry over.
[CHANGELOG.md](CHANGELOG.md) lists what each update brings.

The history was rewritten on 2026-11-23. In a clone made before that, `git pull` fails; run
`git fetch origin && git reset --hard origin/main` instead, which drops local commits.

## Install options

`install.sh` first installs the missing tools: git, python3, Universal Ctags and gh with the system
package manager (apt-get, dnf, zypper, pacman or brew, with sudo when not root), and Claude Code with its
installer (`curl -fsSL https://claude.ai/install.sh | bash`, into your home folder). It installs what it
can and warns about the rest; only a missing git or python3 3.9 or newer stops it. The qodo CLI needs a
Qodo account and is left to you. Then it copies prv to `~/.local/share/prv` and links `~/.local/bin/prv` to it,
and installs the [walkthrough skill](#walkthroughs) into `~/.claude/skills/prv-walkthrough`
(`$CLAUDE_CONFIG_DIR/skills/` when set). It replaces only a copy it installed there or a link to a
prv checkout's skill (also a dangling one); anything else of that name stays, with a warning. Options:

- `--no-deps`: install nothing but prv; only check the tools and warn about missing ones.
- `--dev`: link to the checkout instead of copying, so a `git pull` updates prv and the skill.
- `--no-skill`: do not install or update the walkthrough skill. One installed earlier stays.
- `--reference PATH`: optional, a local clone of the repository you review. `prv new_review` clones
  from it with hardlinks, which takes seconds instead of a full GitHub clone. Without one,
  `prv new_review` clones from GitHub.
- `--repo OWNER/NAME`: the GitHub repository for `prv new_review` (default `scylladb/scylladb`).
- `--uninstall`: remove prv and the skill it installed. The config file stays.

`--reference` and `--repo` are saved in `~/.config/prv/config.json`:

```json
{"reference": "/home/me/work/scylladb", "repo": "scylladb/scylladb"}
```

## Use

```sh
cd my-checkout
prv                    # the branch against its closest fork point on master/main/branch-*
prv upstream/master    # or name the base
prv --fetch            # fetch upstream (or origin) first
```

prv prints a URL with a token: open it in a browser. It listens on all interfaces by default, so you
can open it from another machine by IP; the token is the only guard. Below the main URL (the default
route's address) it prints the same URL with the hostname and with the address of each other
interface that is up and has a link, such as a second network or a VPN (Linux). Use
`--host 127.0.0.1` to keep it local. The port is fixed per repository, so browser settings stick.

To review someone's PR from a folder that holds your checkouts:

```sh
cd ~/work
prv new_review 12345   # checks out PR_12345/<repo> on branch pr12345 and serves it
```

Run it again to bring the checkout up to date: a fast-forward is applied, and a force-pushed PR
keeps the old tip on a branch `pr12345-old-<sha>`. Local changes stop the update instead of being
lost. A PR already merged into its base branch is reviewed against the base commit GitHub reports
for it, so its own commits show. Explanations and line notes are written in the background unless
you pass `--no-explain`. Call paths wait for **Map call paths**.
The checkout skips Git LFS downloads (ScyllaDB's LFS files are PGO profiles that review does not need).

**Pull** in the header does the same update while prv runs, then serves the range from the new fork
point, so a PR rebased onto a newer base shows only its own commits. After a force-push, **Changes
since** the old head shows what the author changed. Pull shows in a checkout on branch `pr<N>` whose
`upstream` remote is on GitHub. It is refused while a Claude thread, an explanation, the AI review, the
Qodo review or the call paths job runs, since they read the working tree. The advanced AI review makes a
Pull wait only while it reads the checkout; with its own worktrees it keeps its own base.

The question box, the GitHub comment box, the review summary and the chat box grow with their text.
Every text box, the commit message's included, has a drag bar along one edge: below the box, or above
the chat box. Drag the bar to resize the box, or double-click it for the default height. A box you
dragged keeps that height as you type, and the chat box keeps it after a send, until you double-click
the bar.

## Changes since an earlier version

**Changes since…** in the side panel lists earlier tips of the branch:

- **Your last review**: the commit of the `gh` user's newest review of the PR, submitted from prv or
  from GitHub. A review that only replies in threads does not count. When the checkout lacks that
  commit, for example after a force push, prv fetches it from GitHub by its sha and keeps it at
  `refs/prv/last-review`; **Read GitHub again** in the GitHub card retries a failed fetch. A review of
  HEAD is listed but not offered, since nothing changed after it;
- the PR head GitHub reported, when this checkout has it and HEAD is not behind it;
- `<branch>-old-*` branches, where `prv new_review` keeps the tip of a rewritten PR;
- reflog entries of the branch that an amend, a rebase, a reset or a fast-forward replaced.

A sha typed into the box works too. The view has two parts:

- The commits of the old tip against the current ones, from `git range-diff`: unchanged, changed,
  new and dropped. A changed commit opens to show how its patch changed.
- One diff of what the author changed. The old tip's changes are replayed onto the current base
  (`git merge-tree`, git 2.40 or newer) and compared with HEAD, so a rebase onto a newer master adds
  nothing. A file whose replay conflicts is left out; its commits above still compare.

GitHub review threads show beside the lines they were written on, including lines the author has since
changed, unless the new base moved that line more than 20 lines. **Hide GitHub** in the header hides them;
your pending line comments stay. **hide** on a thread shrinks it to one line, keeping your pending replies
and an open reply, and **Hide resolved** in the header does that for every thread resolved on GitHub. A
thread's own choice wins over the button; pressing the button drops the choices on the resolved threads
the view shows. Both are kept per browser. The resolved state comes from `gh api graphql` on each read of
GitHub; if that call fails, the GitHub card says "resolved state unknown" and the threads show as
unresolved.

## GitHub review

In "All changes" or a commit's view of a PR, select lines, switch the question box to **GitHub comment**
and press **Save to review**, or press **Reply** under a GitHub thread. The question box keeps the last
mode per browser. The text is Markdown and goes to GitHub as written; **Preview** renders it close to
how GitHub shows it, and the box grows with the text. prv
saves the text as a pending comment in `<git-dir>/prv/github-drafts.json` and shows it under its line,
with edit and delete. **Review** in the header lists the pending comments and posts them, with an
optional summary, as a GitHub review:
Comment, Approve or Request changes. Replies go to their threads in the same step. prv asks before it
posts. A comment or reply that GitHub refuses stays pending. **post now** on a pending reply posts just
that reply to its thread; the other pending comments wait for the review. A comment goes on lines of one
hunk of the PR's diff, as GitHub requires, so lines that only "Whole file" or the unfold buttons show
take none.

A click on a pending comment in the **Review** list opens the view that shows it, marks its lines and
scrolls to it; a pending reply goes to its thread's line, and turns off **Hide GitHub** when Hide
GitHub hides the thread. When no view can show it, a note says why. Scrolling, clicking or typing
before the jump starts stops the click; the same input during the jump keeps the click from scrolling
on to the comment. The click closes the card so it does not cover the code, and **Review** brings it
back with the summary and the chosen verdict kept. While a review posts, the card stays open to show
the outcome. **← Back** returns to where you were when the click stays in the same view.

A comment written in a commit's view goes on that commit, as in GitHub's commit-by-commit review. It
shows in that commit's view, and in "All changes" unless a later commit changes its lines; GitHub then marks
it outdated. A GitHub review goes to one commit, so the head's review carries the summary and the event,
and each older commit written on gets a Comment review of its own, posted after the head's. When GitHub
refuses one commit's review, its comments stay pending and the other commits still post. Request changes
needs a summary or a comment on the head; comments on older commits do not count. GitHub numbers
a commit's lines in the PR's diff up to that commit, which has no removed lines that an earlier commit of
the PR added; prv refuses comments on them. **GitHub comment** is disabled while the reviewed head is not
the PR's head on GitHub.

Review is refused when HEAD is not the PR head GitHub reports, since GitHub places a comment by its line
number. When HEAD or the base moves, after a Pull or a force push, prv renumbers each pending comment for
the new head, so each comment stays on the same lines. prv maps added and context lines through the diff
from the old head to the new one. It maps removed lines through the diff from the old base to the new
one. A comment written on a commit stays on that commit while the commit is in the PR. When a force push
replaces the commit, the comment goes in the head's review, on the lines "All changes" showed. A range
from a removed line to an added line moves only while the lines between its two ends are unchanged. When
prv cannot move a comment, the comment keeps its old lines and the Review card shows why. Review is
refused until you delete the comment or write it again.

**PR status** in the ☰ menu reads every page of commit statuses and check runs for the PR's head commit on
GitHub, which may be newer than your checkout. When one source cannot be read, the card says so and the
other source's checks stay. A source the token may not read, such as check runs without `checks:read`, shows
as a plain note and does not turn the ☰ amber. After one gh call of a read times out (60 seconds), the read
skips its later optional calls: the checks and the resolved state of threads. It still reads the PR, its
comments and reviews, and still makes the calls that find your last review, but does not repeat a login or
compare call that timed out in the same read; a timeout in the PR, comments or reviews ends the read with an
error. On a hung network a read then ends in about 2 minutes.

The card shows what prv read last, with its time ("saved by an earlier run" until this run reads GitHub).
prv reads GitHub on start, after Push and Pull, and after it posts a review or a reply. A Push, Pull, posted
review or reply during a read makes prv read once more when that read ends. GitHub can lag just after a
push. While it still reports the head from before the push, the card says so, and prv reads again by itself
5 seconds later and, if GitHub still lags, 20 seconds after that. Otherwise prv never reads GitHub on a
timer. Past 5 minutes the old head counts as GitHub's answer, as when the branch was force-pushed back to
it. Press **Read GitHub again** in the card to see new checks. Bot reports show the last comment of each
bot, newest update first, the first one open. A bot is a GitHub App account or a login ending in "bot", such
as `scylladbbot`. A PR's issue comment carries no commit, so a report can be about an earlier push; the card
says so.

## Claude sessions

**Show sessions…** at the bottom of the side panel lists two groups:

- prv's runs: threads, explanations, line notes and AI reviews. prv keeps their session ids in
  `threads.json` and `sessions.json`.
- Other sessions in this checkout: every session Claude Code keeps for this folder in
  `~/.claude/projects/` (`$CLAUDE_CONFIG_DIR/projects/` when set), such as the session that wrote the
  change. A session started in another folder is not listed, even when it worked in this checkout.

Click a session for its `cd <folder> && claude --resume <id>` command, which also sets
`CLAUDE_CONFIG_DIR` (and `CLAUDE_CODE_PROJECT_DIR_NAME`) when prv runs with them. A resumed session
runs with your usual Claude Code settings and permissions, not with the read-only tools prv gives its
runs.

### Drive the page from a session

A Claude session working in the same checkout can point the open prv page at code:

```
prv goto src/foo.cc:120          # scroll to line 120 and mark it
prv goto src/foo.cc:120-135      # mark a range
prv goto src/foo.cc:40 --view <sha>   # in that commit's view
prv draft src/foo.cc:120 "Why is this not under the lock?"   # pending GitHub comment
prv draft src/foo.cc:88 --old - < comment.md                 # on removed lines, text from stdin
```

`prv goto` switches the view, scrolls to the line and marks the lines with a bar beside the line
numbers. Lines outside the diff open with **Whole file**. A file the view does not change opens in the
source popup. Without `--view`, a file with uncommitted changes opens in "Uncommitted changes", since
the session reads those line numbers, and any other file in "All changes". When a composer on the page
holds unsent text, the page does not leave or reload the view; it shows a notice with a **Go** link
instead. A tab in the background gets a ● in its title. When the view stays the same, **← Back** (or
`b`) returns to where you were before the jump.

`prv draft` adds a pending comment to the Review card, as if written on the page, and shows its lines.
Nothing is posted until you post the review. The lines must be in one hunk of the PR's diff, numbered as
in the head commit. A file with uncommitted changes is refused, since its line numbers may differ from
the head's.

Notes, answers and comments link the same way. A place such as `commitlog.cc:2083`, `src/foo.cc:12-20`
or a link to `#goto=PATH:LINE[-END]` (with an optional `&view=<sha>`) opens like `prv goto`, in this tab only;
a bare file name opens the one file of that name, or a list when several have it. Inline code naming
something the view's files define, such as `segment::cycle` or `allocate()`, opens its definition, as
Ctrl-click on code does. In a code block with no language, such as a call path, places link the
same way, and so do qualified names (`segment::cycle`) and names called with `(`; a block marked with
a language (` ```cpp `) is code to read as it is and gets no links. **Back** returns to the lines shown
before the jump.

Both find the prv serving the checkout through `<git-dir>/prv/server.json`, which holds its port and
token and is readable only by you. To teach a session, add a line such as this to its `CLAUDE.md`:
"To show me code, run `prv goto PATH:LINE`; to propose a review comment, run `prv draft PATH:LINE TEXT`."

### Chat with the review session

`prv --with-ai-console` (also on `prv new_review`) adds **Chat** to the header: a side panel with the
checkout's review session, a Claude Code session that prv runs on the checkout. prv runs it headless
(`claude -p` with stream-json input and output) and renders the conversation in the panel: replies as
Markdown, tool calls folded with their input and output, updated as claude ends each block of text. Type
in the box at the bottom; Enter sends, Shift+Enter starts a new line. Slash commands and skills, such as
`/compact` or `/since`, work there too. While **Send** is disabled, Enter says why and scrolls to a
permission card that waits for an answer. A message shows above the box until claude takes it, and a
"claude is working" line stays there until claude's turn ends. While the log shows its end, it follows
claude's replies. Any scroll up leaves the end, and new replies then stay below. A **To the end** button
in the corner brings the log back to its end; the button reads **New replies below** once a reply arrives
below the view. A scroll back to the end and a message you send also bring the log back. A link or an
Outline row that goes to a point near the end puts blank space under the replies. The point then reaches
its place: the middle of the log for a link, the top for an Outline row. The point stays there while
claude adds replies. A scroll down stops at the end of the replies, and the log follows again. New replies
then fill the blank space before the log scrolls. While blank space is left, **To the end** stays shown,
and a click on it removes the space.

The status line at the top names the model; `/model sonnet` in the box switches it from the next message
on. A later resume keeps the new model only after the new model has sent a reply. Closing the panel or the
tab does not stop claude. Stopping prv (Ctrl+C or `kill`) interrupts claude's turn and ends claude and its
background tasks; prv prints a warning that names them. The next message resumes the conversation. If prv
dies without its shutdown, as on SIGKILL, claude finishes its turn and its background tasks, then exits; a
prv started meanwhile names that claude and does not start a second one.

- **Review session:** the first message starts claude in the checkout. Its system prompt tells it about
  prv: `.git/prv/review-context.md` (the range, its commits and the PR, rewritten before each of your
  messages) and `prv goto` / `prv draft` to show you code and propose review comments. claude runs `prv
  goto` only when you ask it to show a place, and cites code as `path:line`. The claude session id is
  kept in `.git/prv/console.json`: after **Stop**, a prv restart or a reboot, the next message resumes
  the same conversation, and the panel shows its earlier turns from the transcript. The panel's `claude
  -p` waits for its shell tasks before it exits. An interactive claude that exits while its agents or
  shell tasks still run moves the conversation into a background job with a new session id. prv then
  resumes the session where you typed a prompt last; for a tie, the one with the later reply, such as a
  job that worked on alone. The review session is listed under prv's sessions too.
- **One claude at a time:** two claudes on one conversation write the same transcript, and their
  conversations split. prv refuses to start while another claude runs the conversation, such as a
  background job, a claude you resumed in a terminal, or a review session an earlier prv started in tmux.
  The error names that claude's session and pid, and how to end that claude: type `/exit` in a terminal
  claude, run `claude stop <id>` for a background job, `kill <pid>` for a headless `claude -p`, or open
  an earlier prv's terminal session with `tmux -L prv attach -t prv-review-…` and type `/exit` there.
  While the panel's claude runs, each message checks again: a claude you resumed in a terminal next to it
  holds the message back with the same advice, and a question asked on the page waits until that claude
  ends. A terminal claude that added turns and exited while the panel's claude sat idle also holds the
  message back: the panel's claude has not read those turns, and its answer would fork the conversation.
  Press **Stop**; the next message resumes the conversation with them. prv tells such turns apart by
  their transcript entries: an interactive claude writes `"entrypoint":"cli"`, and a `claude -p` writes
  `sdk-cli` as prv's own claude does, so a `claude -p` resume goes unseen.
- **Settings and permissions:** the review session runs with your user settings only (`--setting-sources
  user`): your permission rules, hooks and model apply. The reviewed branch's `.claude/settings.json` and
  `CLAUDE.md` do not load; claude reads the checkout's files only through its tools. A tool call your
  settings neither allow nor deny shows in the panel with **Allow** and **Deny** and its whole input, as
  **Allow** approves all of it; an input too long to show (200,000 characters) gets only **Deny**. claude
  waits for the answer. In auto mode (`permissions.defaultMode` `auto`), Claude Code approves most calls
  itself, so few reach the panel. A request from a background agent stays open after the turn that
  started the agent ends, until you answer it or claude withdraws it. An `AskUserQuestion` call shows its
  questions with their options and an **Other** box; **Skip** lets claude go on without an answer.
  While a request waits, a question asked on the page says so in its thread, also with the panel closed.
- **One message at a time:** **Send** is disabled while claude works or waits for an answer, and prv
  refuses a message sent then: claude may take it into its turn or run a turn of its own. claude also
  starts turns on its own, such as when a background task ends; those count as work too. **Interrupt**
  ends claude's current turn; the next message continues the same conversation. A message claude never
  takes, because Interrupt came first, a hook blocked it or claude -p has no such command (such as
  `/exit`), shows as a note with its text and, for a hook, the hook's reason; **Send** is enabled again.
  A compaction, by `/compact` or automatic, shows as a note at its place. **Pull** waits while claude
  works or a background task of claude's runs, and no message goes while a pull moves the working tree.
  The panel's status line lists the background tasks.
- **Stop** interrupts claude's turn and closes its input. A claude still running after 10 s, such as one
  that waits for background tasks, gets SIGTERM together with its tool commands. Stop then shows the
  command that continues the conversation in a terminal: `claude --resume <id>` with the same
  `--setting-sources user` and hooks. With claude not running, as after a prv restart, Stop only shows
  that command. After Stop, a question asked on the page waits; only a message typed in the panel starts
  the review session again.
- **Anchors:** your message N and claude's replies to it have the anchor `reply-N`; your messages count
  from 1, slash commands included, and again from 1 at `/clear`, the first message of the new
  conversation. With each message, prv tells the session the message's number. Each heading and bold
  lead-in (a paragraph or list item that starts with bold text) has an anchor: the text lowercased, with
  each run of characters other than letters and digits replaced by one `-`, and no `-` at either end.
- **References:** the session is told to start each numbered point with a bold lead-in, such as
  `**Problem 3: mutex held across the wait.**`, and to write a reference to an earlier point as a link to
  its anchor: `[problem 3](#problem-3-mutex-held-across-the-wait)`. A link to the slug of the first words
  also works: `[problem 3](#problem-3)`. A click scrolls the panel to the linked point and flashes it;
  a folded `<details>` block of a reply around the point unfolds.
  The panel looks for the nearest earlier point with that anchor, then the nearest earlier point whose
  anchor starts with the link's slug, then a later point. Such a link in the review session's answer to a
  page question opens the panel and goes to the latest point with that anchor. In a separate claude's
  answer, such a link only shows a note. A reply's link to another page, such as a web link or a relative
  link to a file, opens in a new tab.
- **Diagrams:** a `mermaid` code block in a reply in the chat or in an answer to a page question is drawn
  as a diagram, an image with its source under **Source**. A block Mermaid cannot parse, or whose image
  would be over 2 MB or 40 million px, stays as code with the reason under it; a block over 5000
  characters stays as code with a note, since Mermaid blocks the tab while it draws. Other Markdown, such
  as a GitHub comment from any commenter, shows `mermaid` blocks as code. A diagram is drawn when it
  first shows on the screen; in the chat, when it comes within one panel height of the view.
- **Places and names:** a place such as `calc.py:9-10` opens as `prv goto` opens it, with the line
  numbers the session sees; **Back** returns when the page did not have to switch or reload the view.
  Inline code that names a function or type defined in the view's files opens its definition, as
  elsewhere on the page.
- **Rules on resume:** a resumed conversation keeps its first system prompt, so the `SessionStart` hook
  gives the panel's claude these rules at each start, also for a conversation that started in tmux. A
  conversation that started in the panel has the rules in its system prompt, so a claude that resumes it
  in a terminal still writes these links.
- **Outline:** **Outline** lists your messages, numbered, with the headings and bold lead-ins of each
  reply. A click scrolls to the point.
- **Review state with each message:** before each of your messages reaches the review session, prv adds
  what changed in its review state since your previous message: your questions to Claude on lines of the
  diff and their answers, GitHub review threads (with their state) and the PR conversation, your pending
  GitHub comments and AI review findings. The first message, and the first after a `/compact` or a
  `/clear`, gets the whole state. So you can ask "did the author answer Gleb's comment?" or "is anything
  I asked still open?" without pasting threads.

  prv adds the digest with Claude Code `UserPromptSubmit` and `SessionStart` hooks given to that session
  alone (`--settings`), and keeps what each session was told in `.git/prv/digests.json`. One digest is at
  most 9,000 characters; items that do not fit come with the next messages. Each text is cut at 600
  characters; `prv context --full` prints it whole. With no prv running, messages go through without a
  digest.
- **Ask in the chat:** while the panel is open, **Ask** in a line's box sends the question to the review
  session as `place: question` (`calc.py:9-10: why sum?`), and the answer also shows in the thread on
  the page. In a commit's view with **Whole PR** checked, the place adds `, about the whole PR`. The
  question tells claude that the page already shows those lines, so claude runs `prv goto` only when the
  question asks to show a place. prv sends only when claude is idle, no permission request or
  `AskUserQuestion` is open in the panel, no other question from the page is in the session, no pull
  moves the working tree, no other claude runs the conversation, and the review session was not stopped
  with **Stop**. Otherwise the line's box says why and offers two buttons: **Send when it is ready**
  waits, then sends; **Ask in a separate session** asks a claude of its own, as without the panel. A
  waiting question has a **cancel** link. A sent one has **stop waiting**, for a turn that does not end:
  prv keeps the text so far and takes the next question.
- **Answers and follow-ups:** the answer is all text claude wrote in the turn, without its tool calls. An
  interrupted turn gives the text written up to then, marked as interrupted. The review state digest
  leaves out these questions, because the session has them already. A follow-up in the same thread names
  the question it follows (`calc.py:9-10, follow-up to "why sum?": where is it used?`), so "it" means the
  thread's subject, not the code on the lines. On a note (a GitHub comment, an AI finding, an explanation
  or a call path), the note's text goes with the thread's questions to the review session until claude
  answers one. A separate claude that continues a thread gets the thread's review-session questions and
  answers it has not seen. **Add to batch** always asks a separate claude.
- **To chat** in a line's box opens the panel. The button shows only while the panel is closed; with
  the panel open, **Ask** sends the question to the review session.

The review session runs commands as you. With the flag prv serves https, so the token in the URL does not
cross the network in clear text. The certificate is self-signed and kept in `~/.config/prv/tls/`, so the
browser warns once per certificate: proceed if its SHA-256 fingerprint matches the one prv prints. prv
makes a new certificate when an interface address or the hostname is one the certificate lacks, and 30
days before it expires. Anyone with the URL can make the review session run commands, so share the URL
with nobody. The https page is a new origin to the browser, with its own theme, layout and Viewed marks.

The page runs only its own scripts: its Content-Security-Policy allows a script only with a random nonce
that is new on each load. The policy allows stylesheets, fonts and prefetches only from prv. Markup that
slips past the sanitizers, in a comment, a reply or a diagram, then cannot run a script, so it cannot read
the token. Such markup also loads no script, style, font or image from another host. An element inside
rendered Markdown that carries a page control's class or attribute, such as `class="ask"` or
`data-ghpost`, triggers no page action when clicked. The page finds its fixed controls, such as the
message box and Send, by id even when such markup carries the same id. The sanitizers stay the main guard.
Such markup can still restyle the page's buttons. It can also navigate away, by a meta refresh or a link
click, and so send the page's URL, token included, to another host.

### Review state for any session

`prv context` prints the same review state for any Claude session in the checkout, or for you:
the whole state, not only the changes. `--section` picks sections (`pr`, `questions`, `github`, `drafts`,
`findings`; repeatable), and `--full` prints every text whole, with no 30,000-character limit. Text that
people or Claude wrote is fenced and marked as data. Tell a session of your own about it as you would
about `prv goto`.

## Commit and push

In "Uncommitted changes", **Commit all changes** runs `git add -A` and `git commit`. **Amend the last
commit** folds the changes into the newest commit of the range; an empty message keeps the old one.
Commit is refused while a Claude thread with "Allow edits" runs.

`prv --allow-push` shows **Push** for an open PR whose author is your `gh` login. It reads the PR from
GitHub again, then shows the target branch, the commits to push and, after an amend or rebase, the
commits the push removes. The push is `git push --force-with-lease`, leased on the commit GitHub
reported, so it fails if anyone pushed to the branch since. It pushes to a remote whose only push URL is
the PR's head repository on github.com, or to its GitHub URL in the scheme your upstream or origin remote uses.

While `--allow-push` is set, anyone with the URL can push to your PR, since prv listens on all
interfaces by default. Combine it with `--host 127.0.0.1` when you do not need remote access.

## How Claude runs

prv starts `claude -p` in the checkout with read-only tools: Read, Grep, Glob and git read commands
through `prv.py git`, a wrapper that refuses options that write files or run programs. It uses
`--setting-sources user`, so a reviewed branch's `.claude/settings.json` cannot change Claude's
permissions. "Allow edits" in the question box lets Claude edit files (never commit).

Subagents (the Agent, Task and Workflow tools) are denied, since `--allowedTools` alone does not stop
them. The advanced AI review runs its reviewers as separate `claude -p` runs instead of subagents. prv
runs explanations, line notes and call paths with `FORCE_PROMPT_CACHING_5M=1`: each run's turns follow
each other within seconds, so the cheaper 5-minute cache is enough. Questions keep the 1-hour cache for
their follow-ups, and the AI review and the advanced AI review keep it because one answer can take over
5 minutes.
`CLAUDE_CODE_PROMPT_CACHE_TTL`, `ENABLE_PROMPT_CACHING_1H`, `ENABLE_PROMPT_CACHING_1H_BEDROCK` or
`FORCE_PROMPT_CACHING_5M` in prv's environment wins; `promptCacheTtl` in settings.json does not. The
chat panel's review session gets neither the tool denial nor the 5-minute cache: it runs with your
permission rules and asks you in the panel for the tools they do not cover.

A question about a commit, "All changes" or "Changes since" runs Claude in a worktree of that commit
(the view's head), under `<git-dir>/prv/wt/`. Grep and Read then see the files as the commit has them,
so a file renamed by a later commit keeps its old name. A **Whole PR** question about a commit reads
the head's worktree instead. The worktree has no submodules. A turn with
"Allow edits" runs in the checkout itself. prv removes a worktree once no thread uses it. The
explanations, the AI review and the call paths work the same way: a run reads a worktree of the head, or
of the commit for a commit's notes, removed when the run ends. A run on the commit the checkout is at,
with no tracked changes, reads the checkout itself and so sees its submodules.

There is no cost cap by default. Pass `--max-budget-usd` to `prv explain`, `prv callpaths` or `prv new_review`
to set one. `prv new_review` applies it to the explanations. `prv callpaths --commits` applies it to each commit's run.

## Walkthroughs

A walkthrough explains a code path, a review question or a PR to someone else: numbered marks on the
lines that matter, each with a note, served as a prv page the reader steps through. prv shows notes only
on diff lines, so `skills/prv-walkthrough/walkthrough.py` makes a scratch worktree with one commit that
adds a `WALKTHROUGH N: ...` comment above each line, imports the notes with `prv explain --import` and
serves the worktree. The reader's checkout is not touched. A note's "mark N" and `path:line`
references become links to the walkthrough commit's lines, and each note links the previous step's
mark at its top and the next one's at its end.

In Claude Code, ask for it ("walk me through how X reaches Y in prv") or run `/prv-walkthrough`.
Without Claude, write the spec and run the script yourself:

```sh
python3 ~/.claude/skills/prv-walkthrough/walkthrough.py create SPEC.json --serve
python3 ~/.claude/skills/prv-walkthrough/walkthrough.py clean NAME
```

`walkthrough.py -h` prints the spec format; [`SKILL.md`](skills/prv-walkthrough/SKILL.md) has the
details. [`PROMPT.md`](skills/prv-walkthrough/PROMPT.md) is a prompt that builds the same walkthrough
in a Claude session without the skill.

## Files

Everything prv writes for a checkout lives in `<git-dir>/prv/`: threads, explanations, review findings,
call paths, the ids of its Claude sessions, the cached GitHub data and your pending GitHub comments. The
advanced review's base worktrees live in `~/.cache/prv/blind/` (`$XDG_CACHE_HOME/prv/blind/` when set)
while the review runs. `lock` holds the pid of the prv serving the checkout, and `server.json` its port
and token for `prv goto`, `prv draft` and `prv context` (with `--with-ai-console`, also the certificate
they trust).

## Tests

```sh
python3 -m unittest test_prv.py
```

## Third-party code

`vendor/` holds [highlight.js](https://highlightjs.org/) (BSD-3-Clause),
[marked](https://marked.js.org/) (MIT), [DOMPurify](https://github.com/cure53/DOMPurify)
(Apache-2.0 or MPL-2.0) and [Mermaid](https://mermaid.js.org/) 11.17.2 (MIT), each with its license
header. The page loads Mermaid only when it draws a diagram.

## License

MIT, see [LICENSE](LICENSE).
