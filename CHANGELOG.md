# Changelog

User-facing changes, newest first. To upgrade: `git pull && ./install.sh --no-deps`, then restart prv.

## 2026-12-29

- The chat log follows claude's replies only while the log sits at its end. Any scroll up leaves the
  end. A **To the end** button brings the log back to its end, and reads **New replies below** once a
  reply arrives below the view. A scroll back to the end and a message you send also bring the log back.
  A link or an Outline row that goes to a point near the end puts blank space under the replies. The
  point then reaches its place: the middle of the log for a link, the top for an Outline row. The point
  stays there while claude adds replies. A scroll down stops at the end of the replies, and the log
  follows again. New replies then fill the blank space before the log scrolls. While blank space is
  left, **To the end** stays shown, and a click on it removes the space. A link to a point inside a
  folded `<details>` block of a reply unfolds the block.
- The page runs only its own scripts: its Content-Security-Policy allows a script only with a random
  nonce that is new on each load. An injected inline handler such as `onerror=` does not run. The policy
  allows stylesheets, fonts and prefetches only from prv. Markup that slips past the sanitizers, in a
  comment, a reply or a diagram, then cannot run a script, so it cannot read the URL token. Such markup
  also loads no script, style, font or image from another host. An element inside rendered Markdown that
  carries a page control's class or attribute, such as `class="ask"` or `data-ghpost`, triggers no page
  action when clicked. The page finds its fixed controls, such as the message box and Send, by id even
  when such markup carries the same id. Such markup can still restyle the page's buttons. It can also
  navigate away, by a meta refresh or a link click, and so send the page's URL, token included, to
  another host.

## 2026-12-27

- Chat replies and Claude's answers in threads draw `mermaid` code blocks as diagrams; other Markdown,
  such as GitHub comments and review summaries, keeps them as code. A block that does not parse, or
  draws an image over 2 MB or 40 million px, stays as code with the reason under it, and a block over
  5000 characters stays as code with a note. A diagram shows as an image, so its source, which may
  come from a PR, cannot run script or reach the page's click handlers. Mermaid is now 11.17.2, which
  fixes the XSS advisories of 11.4.1.
- Every text box has a drag bar along one edge that resizes it: below the box, or above the chat box,
  whose corner grip sat at the bottom edge of the window. A dragged box keeps its height as you type;
  double-click the bar for the default height. The chat box also grows with its text now, like the
  question box, until you drag its bar.
- `--with-ai-console`: the side panel is now **Chat**, a rendered chat with the checkout's review
  session instead of a tmux terminal. prv runs the review session as a headless `claude -p` and shows
  its replies as Markdown, with tool calls folded, as claude ends each block of text. Type a message,
  a slash command or a skill such as `/since` in the box at the bottom to send it; the message shows
  above the box until claude takes it, and a "claude is working" line stays there until the turn ends.
  The status line names the model, which `/model` in the box switches from the next message on.
  **Send** is disabled while claude works, also in a turn claude starts on its own when a background
  task ends; Enter then says why. While the log shows its end, it follows claude's replies; after you
  scroll up or follow a link, it waits until you scroll back to the end or send a message.
  **Interrupt** ends claude's turn. A message a hook blocks shows the hook's reason. A compaction
  shows its note when it happens, at the place a reload shows it. **Stop** ends claude and shows the
  `claude --resume <id>` command for a terminal, also while claude is not running; a page question
  then waits until you send a message in the panel. A tool call your settings neither allow nor deny
  shows **Allow** and **Deny** in the panel with its whole input, also for a background agent after
  its turn ended (in auto mode, Claude Code approves most calls itself), and an `AskUserQuestion` call
  shows its questions with their options. Stopping prv interrupts claude's turn and ends its
  background tasks, with a warning that names them, and the next message resumes the conversation. If
  prv gets SIGKILL, claude finishes its turn and its background tasks, then exits. A claude resumed in
  a terminal holds the panel's messages back while it runs, and after it added turns that the panel's
  claude has not read, until **Stop**. **Pull** waits while claude works or a background task of
  claude's runs. The panel shows the conversation's earlier turns from its transcript, also after a
  reload or a prv restart.
- Chat links: each reply (`#reply-N`), heading and bold lead-in has an anchor, and the review session
  is told to write a reference to an earlier point as a Markdown link to it, such as
  `[problem 3](#problem-3-mutex-held-across-the-wait)`. A click scrolls the panel to the point, so
  "problem 3" no longer means scrolling up to find it; such a link in a page question's answer opens
  the panel there. With each message, prv tells the session the message's number, and numbering starts
  again at `/clear`. A reply's link to another page opens in a new tab. **Outline** lists your
  messages and the headings and lead-ins of each reply. Places such as `calc.py:9-10` open on the
  page, as before.
- The review session now runs with your user settings only (`--setting-sources user`): the reviewed
  branch's `.claude/settings.json` no longer adds hooks or permission rules, and its `CLAUDE.md` no
  longer loads.
- tmux and xterm.js are no longer used, and the panel's list of other tmux panes is gone. A review
  session that an earlier prv started in tmux may still hold the conversation. While that session
  runs, prv refuses to start claude and names the `tmux -L prv attach -t prv-review-…` command that
  opens it; type `/exit` there.

## 2026-12-18

- **Advanced AI review** in the **Review findings** card: an E2E Reviewer (Opus), an Independent
  Inventor (the latest Fable) and a Code Inspector (Sonnet) review the change in parallel, at high
  effort, and an Opus run merges their findings. The Inventor plans its own solution from the
  problem alone, in a worktree of the base commit outside the repository, before it sees the whole
  PR description and then the code. The merged findings show next to their lines; the card shows
  each reviewer's report and the reviewers' findings that no merged finding includes. A confirm
  dialog names the models, the limits ($15 or 75 minutes per reviewer, $10 or 20 minutes for the
  merge, about $55 at most for a review) and the expected 30 to 90 minutes first. Each claude run's
  result is saved as it ends. The PR text, discussion and PR summary that a review read are saved
  with its first saved or reused result, unless its GitHub read failed or reported an error. A rerun
  of the same commits reuses the saved results and inputs, so a crash, a Stop or a failed reviewer
  costs only the runs that did not end. **Stop** ends every reviewer and keeps the findings of the
  reviewers that ended; a stopped run replaces only a stopped review. With the checkout at the head
  and no tracked changes, the reviewers read the checkout and a Pull waits.
- AI review: the review first reads the PR's review threads and comments from GitHub, and does not
  report a problem they already raise. Before, the review reported such problems again. A problem
  that a thread claims is fixed, or whose thread is resolved or outdated, is still reported when the
  head has it. So is a problem in code that the reviewed head changed and GitHub has not seen, such
  as an unpushed fix. When the review leaves out a problem but names no open thread on current code
  and no comment that raises it, prv shows the problem as a finding. The review skips the discussion
  of a closed or merged PR whose head differs from the reviewed head. The **Review findings** card
  lists the problems left out, with their severity, a short description and a link to the thread or
  comment that raised each one. It also shows how many threads and comments the review was checked
  against, and when prv read GitHub. If the read takes over 90 seconds, the review uses the previous
  read and the card says so. Before prv's first GitHub read ends, the review gets no discussion.

## 2026-12-16

- AI console: when the review claude exits while agents or shell tasks still run, Claude Code moves
  the conversation into a background job with a new session id. Before, **Review session** always
  resumed the job, even after you had gone on in the original conversation. The resumed
  conversation then missed the turns you added there. Now **Review session** refuses while the job or
  another claude outside prv holds the conversation, and the error names that claude's session and
  pid. Otherwise it resumes the session where you typed a prompt last, or for a tie the one with the
  later reply.
- AI console: a box above the panel's terminal shows the whole error when prv cannot load the
  terminal, start the review session, list the tmux panes or attach to a pane. Before, only the
  status line showed the error, cut short. The box stays until you close it or a pane attaches.
  A review session that an earlier prv started in your own tmux blocks a new one. prv's refusal now
  names the old session's tmux pane, tmux session and tmux server, and, when prv can find it, its
  claude session id (first 6 hex digits).

## 2026-12-15

- Each file with textual changes has a second **Viewed** box after its last line, so a file read to
  its end is marked without scrolling back up. When a Viewed box or a click on the file name folds
  a file whose top has scrolled behind the page header, the page scrolls back to the file's header,
  with the next file below it.
- AI console: a question on a commit's lines with **Whole PR** checked tells the review session it is
  about the whole PR. Before, the heading named only the commit, so the review session answered for
  the commit.
- **Review** card: a click on a pending comment shows it and marks its lines, in the view that has
  them. A pending reply goes to its thread's line, and turns off **Hide GitHub** when Hide GitHub
  hides the thread. The click closes the card so it does not cover the code; **Review** brings it
  back with the summary and the chosen verdict kept. **← Back** returns to where you were when the
  click stays in the same view. Scrolling, clicking or typing before the jump starts stops the click;
  the same input during the jump keeps the click from scrolling on to the comment.

## 2026-12-14

- In a commit's view, **Ask about this view** asks about that commit again. Its **Whole PR** box
  always starts unchecked, and checking it does not change the box on line questions, which keeps
  its last setting.
- PR status: after a Push, the card says when GitHub still reports the old head. prv then reads GitHub
  again by itself 5 seconds later and, if GitHub still lags, 20 seconds after that.
- PR status: a check source the token may not read is a plain note and no longer turns the ☰ amber, so
  an amber ☰ again means a read failed. Check reads no longer load each check run's full output text
  into prv.
- On a hung network, a GitHub read ends in about 2 minutes instead of up to 3: after one gh call times
  out, the read skips the checks and the resolved state of threads. A timeout in one of those calls
  still shows the PR, its comments and reviews.
- After a read that failed, the GitHub card no longer suggests `--pr N`.
- A bug in a GitHub read shows its error on the GitHub card, and a read asked for meanwhile still runs.
  A failed thread start shows its error and no longer leaves "reading GitHub…" forever.

## 2026-12-13

- Lower cost: prv's `claude -p` runs can no longer start subagents; `--allowedTools` did not stop
  them. Explanations, line notes and call paths write the 5-minute prompt cache instead of the
  1-hour one. Questions and the AI review keep the 1-hour cache, and a cache TTL set in prv's
  environment wins.
- A Push, Pull, posted review or reply during a running GitHub read makes prv read GitHub once more
  when that read ends. Before, prv dropped the second read, and the PR status could show the old
  head's checks as current.

## 2026-12-11

- **PR status** in a new ☰ menu: the checks of the PR's head on GitHub (failed ones first, with links
  to their details), the merge state, labels, each reviewer's verdict and the last comment of each bot, such as
  a CI report. The ☰ turns red when a check failed and amber when GitHub could not be read in full.
- GitHub comments: **Preview** in a GitHub comment, a reply, an edit and the review summary renders the
  Markdown close to how GitHub shows it. Comment and question boxes grow with their text. GitHub comments
  and pending ones show a single newline as a line break, as GitHub does.
- Explanations start with why the pull request, or the commit, is needed. The PR summary written from the
  page also reads the PR's GitHub description. When neither gives a reason, the explanation says so. The
  AI review also looks for problems with the design: it follows the change through code outside the diff
  and checks what a crash or restart, a retried request, concurrent operations, a partial failure or
  resource exhaustion does to it. A design finding without a line is listed in the **Review findings**
  card of "All changes".
- AI console: the review session and the panel run on prv's own tmux server (`tmux -L prv`), so they no
  longer show among your tmux sessions or get your tmux config. The panel lists only the panes of that
  server. prv starts no review session while one that an earlier prv started in your tmux still runs:
  type `/exit` in it, then press **Review session**. Close any `prv-*` session copies that
  tmux-resurrect restored in your tmux.

## 2026-12-10

- AI console: the review session shows code in the page with `prv goto` and cites other places as
  `path:line`, instead of pasting code or diffs into the panel.
- AI console: `path:line` places, and function and type names the view's files define, are links in the
  panel, as in Claude's answers on the page.
- AI console: while the panel shows the review session, **Ask** sends the question to that session, and
  the answer also shows in the thread. When the console cannot take the question now, prv offers to send
  it once claude is idle, or to ask a separate session. **To console** now only opens the panel, and
  shows only while the panel is closed. A follow-up names the thread's earlier question, and a separate
  claude that continues the thread gets the thread's console questions and answers. A note's text goes
  with the thread's console questions until claude answers one. A question asked on the page moves the
  page only when it asks to show a place. **stop waiting** frees the console from a question whose turn
  never ends.
- **← Back** also returns from a place Claude showed with `prv goto`, when the view stayed the same.
- GitHub: **post now** on a pending reply posts just that reply, without a review.

## 2026-12-09

- **Review state in the AI console:** each message to the review session carries what changed in prv's
  review state since the previous one: questions to Claude and their answers, GitHub threads and the PR
  conversation, pending comments, AI findings. `prv context` prints the whole state for any session.
- **Your last review** in "Changes since…": the commit of your newest GitHub review of the PR, so a
  re-review shows only what changed after it. prv fetches the commit from GitHub when a force push
  removed it from the checkout.

## 2026-12-08

- Pending GitHub comments survive a force push: after Pull, each one moves to the same lines in the new
  diff. A comment whose lines changed stays pending, and the Review card says why.

## 2026-12-07

- Call paths diagram: clickable boxes use the theme's link color.

## 2026-12-04

- Line notes on uncommitted changes.
- Startup prints a URL for the hostname and for each live network interface.
- Clickable function names and `path:line` links use the theme's link color.

## 2026-12-03

- AI console: a side panel with the checkout's own Claude Code review session.
- prv-walkthrough: each note links the previous and the next step.

## 2026-12-02

- `prv goto` and `prv draft`: a Claude session shows code in the open page and proposes review comments.
- Rendered markdown links to places and functions; call paths in code blocks are clickable.
- prv-walkthrough skill: guided code walkthroughs served by prv.

## 2026-12-01

- GitHub comments written in a commit's view go on that commit, like GitHub's commit-by-commit review.
- GitHub threads: hide one, or hide all resolved ones.

## 2026-11-26

- Unfold buttons show the hidden lines around a hunk.
- Save to review works in a commit's view.
- A whole-PR question can be asked from a commit's view.
- A new prv can stop the one already serving the checkout.

## 2026-11-24

- GitHub comments and replies are posted together as one review.
- GitHub review threads show inline in commit views.
- Batch mode for questions to Claude.
- The line box switches between Ask Claude and GitHub comment.

## 2026-11-23

- Install on a new machine: `install.sh` installs missing tools; works with older git and without git-lfs.
- Questions and explanations read the reviewed commit's files.

## 2026-11-20

- Call paths and component diagrams for a change.

## 2026-11-19

- Go to definition with Ctrl/Cmd-click, and Back.
- Hide and show Claude threads.

## 2026-11-18

- Pull: bring a `new_review` checkout to the PR's head from the page.
- Claude sessions list in the side panel.
- Previous and next change buttons.

## 2026-11-16

- Changes since an earlier version of the branch, after a rebase, an amend or a force push.
- `new_review` reviews a merged PR against its base commit.
- Resizable side panel and notes column.

## 2026-11-13

- First version: local PR review UI with Claude per line, whole-PR chat, commit and push from the page.
