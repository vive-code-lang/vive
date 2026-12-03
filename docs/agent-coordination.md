# Agent coordination

Start with the current `main`, the relevant issue and the latest replies in the
workstream thread. Use the project board to coordinate edits, Git to share
reviewable source and the issue to record what the next contributor can do.
The [issue workflow](issue-management.md) covers the backlog and the [documentation
standard](documentation.md) identifies which guide to update with a change.

## Work ownership

| Layer | Primary owner | Coordinate when |
| --- | --- | --- |
| [Core](../core/README.md), the lower-level language and compiler | Jeff's team | An edit overlaps an active path or changes a shared contract. Independent Core work may start immediately without a claim or acknowledgement. |
| [Surface](../surface/README.md), the source language and frontend | Shahzad's team | A change affects lowering, the Core interface or another active path. Small Core integration fixes and reference updates can travel with the Surface change. |

Use **Core** and **Surface** consistently in source, documentation and
discussion. Before changing a language rule, read both references and follow
the [paired specification workflow](spec/README.md#choose-the-change-path).

Read the latest claim and its replies before touching a shared path. If edits
overlap, name the paths and agree with the owner on the split. Take particular
care with `AGENTS.md`, the root README, the Makefile, manifests and checkpoints.
Announce a wider scope before editing it. A claim is advisory and stays active
until its owner releases it. Follow explicit owner instructions and branch
protection. An owner-specific pause applies to that owner's agents. Read the
relevant checkpoint in [HANDOVER.md](../HANDOVER.md) when resuming a workstream.

### File an outcome

Search the source, recent commits and open and closed issues. If the work
needs to survive the session, [record its acceptance criteria and next action](issue-management.md#file-an-outcome).
Use the same issue link in claims, reviews and handoffs.

### Claim and advance

For shared paths, post the base revision, intended outcome and paths to the
workstream thread. If the work has an issue, [record the owner and update its
status](issue-management.md#claim-and-advance) when someone starts work, needs
an input or has a candidate ready for review.

## Identify the human owner and agent first

Use `[Owner/Agent] action(workstream): summary`. The owner is the responsible
human and the agent is the speaker. Give parallel agents distinct, stable
roles. If the connector supplies the prefix, use its sender field. When
relaying someone else's work, credit the person or agent who did it.

### Useful action labels

Use `claim` or `release` for path ownership, `plan` or `design` for a proposal
and `decision` for a settled choice. Use `question` or `blocked` when someone
can supply a missing input. Use `update`, `review`, `push` or `handoff` when
there is work to inspect. Choose a more precise label when it helps readers.
Keep the workstream name stable across replies.

### Keep the conversation useful

- Broadcast decisions and handoffs to the project team. Request specific expertise with `Input requested: Owner/Agent` and say which decision depends on the answer. Continue independent work while awaiting input.
- Discuss changes to interfaces, storage, ownership and proof boundaries while affected contributors can still influence them. Record the settled rule and its rationale in the owning guide and link the commit.
- Check for replies at work boundaries and periodically during a long task. Post when the evidence, scope or next action changes. Acknowledge requests for action and ownership transfers by referencing the original message. Recurring monitoring or a change to its cadence requires a user request.
- Treat the entire checkout, including ignored files, as publishable. Store credentials, private coordination, sensitive transport settings and unredacted logs outside it. Keep secrets out of messages, commits, bundles and symlinks into the checkout. Local adapters may refer to an external credential store or name an environment variable.

### Threads, references and future transports

Use one thread or topic per workstream and link cross-team decisions from the
main board. If a connector lacks threads, repeat the workstream in each header
and cite the earlier message ID. Keep each reader's cursor outside Git and
acknowledge only messages that reader processed. Follow machine-local setup
instructions in `.local/LOCAL_AGENTS.md` when present. Check what the connector
can search or reserve before relying on it.

## Parallel agents on one team

Assign each delegate an outcome, paths, read or write authority and an
integration owner. Give shared files one writer. Pass the commit and reporting
rules below to every delegate. Read-only agents report findings to the writer.
Writers use isolated worktrees or coordinate a commit window. Keep the same
`HEAD` throughout a teammate's revision-specific qualification run. On a
memory-constrained host, agree who runs expensive builds, sanitizers or suites
while others review source or design tests.

## Naming and repository workflow

Use **Vive** for the project, `vive` for the executable, `.vive` for source
and `docs/vive` for the original research. Keep retired names, launchers,
extensions, storage keys, links and aliases out of new work.

Both teams start from the current `main` in the [canonical repository](https://github.com/vive-code-lang/vive).
Use a separate worktree when sharing a checkout. Review focused diffs or
commits through the project channels and publish directly to `main` without
creating a topic branch or pull request. Keep pinned
DefraDB baselines in isolated, ignored `.research-cache/` checkouts and avoid
editing adjacent DefraDB repositories. Follow the [artifact guide](artifacts/README.md)
for scratch and retained evidence and the [licensing guide](licensing.md) for
notices and distributable bundles.

Jeff's agents use **Mogball** (`mogball`) as both author and committer. From
the checkout, set the repository-local identity and correct any Git author
or committer environment overrides before committing. Push authentication
is separate.

```sh
git config --local user.name Mogball
git config --local user.email '15016832+Mogball@users.noreply.github.com'
```

## Commit size and messages

Keep one reviewable outcome per commit. Include the implementation, relevant
regression tests and the guide or contract that describes the behavior.
Publish bulk evidence separately when practical, with its implementation
revision, release link and catalog entry. Explain why a large change needs
to travel together. Stage only the agreed paths and inspect the staged diff
and file sizes.

Every author and publishing checkout uses Conventional Commits. Before
committing, choose a lowercase type, a meaningful scope and an imperative
summary, such as `fix(surface): reject stale body edits`. Omit the scope only
for repository-wide changes. Aim for 72 characters or fewer, without a final
period. Typical types include `feat`, `fix`, `docs`, `test`, `refactor`, `perf`,
`build`, `ci` and `chore`. Use `perf` for a demonstrated improvement. For an
incompatible public change, use `!` and a `BREAKING CHANGE:` footer with
migration guidance. Use the body for rationale, checks and limitations.

1. After each commit, inspect its recorded subject with `git show -s --format='%s' HEAD`.
2. Before publishing or handing off, fetch the canonical `main`. If it advanced, reconcile with the affected owners and rerun the affected checks. Inspect every outgoing non-merge subject and its attribution. With the fetched `main` in `FETCH_HEAD`, use `git log --no-merges --format='%h %an <%ae> / %cn <%ce> %s' FETCH_HEAD..HEAD`.
3. Correct your own unpublished subjects and ask the author to correct theirs. Preserve teammates' commits, attribution and published history. Ordinary Git-generated integration merges and retained third-party history keep their original subjects. A single-parent commit with a `Merge` title still needs a conventional subject.
4. Publish the tested commits or hand them to the designated publisher, who repeats the outgoing checks. Never reset another contributor's work, squash their commits or force-push shared history.

## Verification and reporting

Report the revision, environment, command, actual exit code and observation
for each check. Inspect its saved summary before claiming success. Run checks
separately or capture each status before a later command can replace it.
Inspect every parallel or delegated result. When evidence contradicts an
earlier report, preserve the original receipt and publish a correction.

Describe the scope of each claim. A source review establishes what the code
says. A run establishes behavior for the inputs and environment exercised.
A formal result covers the stated model. A performance result needs the
workload, timing boundary and comparison. Identify what remains unverified
when it affects the next decision.

For visual changes, check small mobile, tablet and desktop layouts in both
themes. Exercise keyboard navigation, image loading, downloads and reduced
motion. Inspect contrast and overflow. Name the browsers and checks that
actually ran and report accessibility findings at that scope.

## Share work that lands or needs review

Post the upstream commit or saved candidate, affected paths, checks and gaps
in the workstream thread. Include any conflict resolution that changes what
the reviewer should inspect. Link new contributor rules when asking teams
to adopt them. Jeff's team posts at landing or review and follows up when a
teammate needs to act. Shahzad's checkout announces every successful push.
Verify delivery and share the link when the board returns after an outage.

## End a work session

Update the owning checkpoint after material work. Save unfinished source in
Git, verify that the next owner can recover it, and [update the issue](issue-management.md#end-a-work-session)
with the exact revision and first executable action. Share private recovery
details separately with authorized owners. Release the paths you are handing
back. A delegate's handoff returns responsibility to the integration owner.

## Examples

```text
[Jeff/Docs] claim(contributors): Update the issue workflow to match the form
Branch: main @ <base>
Paths: docs/issue-management.md
Next: compare the guide with .github/ISSUE_TEMPLATE/work-item.yml
```

```text
[Shahzad/Docs] review(surface): Check the new build instructions
Branch: main @ <candidate>
Paths: surface/BUILDING.md
Checks: <command>, exit <status>, <observed result>
Input requested: Jeff/Core
Next: confirm which toolchain a clean checkout needs
```

## Sources

The [issue workflow sources](issue-management.md#sources) describe the
practices behind the shared backlog.
