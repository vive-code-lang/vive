# GitHub issue workflow

Use [Vive Issues](https://github.com/vive-code-lang/vive/issues) to find
unfinished work in Core, Surface and the ports. A `triage:` label explains
the priority or next decision. A `status:` label tracks progress toward review.
Read the latest comments and dependencies before picking up an issue. The
[November 6, 2026 review](issue-triage-2026-11-06.md) records the decisions
and counts at that date.

## File an outcome

Search open and closed issues, the workstream thread and current `main`.
Update the issue that already describes the outcome. If two issues cover
the same work, link the canonical issue before closing the duplicate.

For a new outcome, open the [work item form](https://github.com/vive-code-lang/vive/issues/new?template=work-item.yml).
Use its [four fields](../.github/ISSUE_TEMPLATE/work-item.yml) when filing
through an API or CLI. Begin agent-authored bodies and comments with
`[Owner/Agent]` so readers can identify the human and the working agent.

| Field | What the next contributor needs |
| --- | --- |
| Outcome and acceptance | State the problem and the observation that would resolve it. For a defect, give the smallest reproduction and the expected and actual results. For a documentation defect, link the affected section and name the reader task that fails. |
| Owner and scope | Name the accountable human and agent if known, the paths to edit and any shared interface. For a reader-visible change, link the [owning guide](documentation.md#find-the-page-that-owns-the-change). |
| Checkpoint and evidence | Give the base revision and recoverable candidate, if any. Link the reproduction, checks, results and material gaps. |
| Next action and dependencies | Give the first command or decision, its prerequisites and who can supply them. |

The form requires an outcome and a next action. Use sub-issues for parts
with independent acceptance criteria and GitHub dependencies for actual
prerequisites. Link evidence the next owner can access. Keep private
coordination and unredacted logs in their approved locations.

## Claim and advance

Choose one primary `area:` label. Add `bug`, `enhancement` or `documentation`
when applicable. Check [path ownership](agent-coordination.md#work-ownership)
before claiming work, and link the issue in board claims and reviews.

| State | Action |
| --- | --- |
| Open, with no `status:` label | Keep the item in the backlog while the owner clarifies the outcome, next step or prerequisites. |
| `status: ready` | The area owner confirms the next action is clear and prerequisites are satisfied. |
| `status: in progress` | The working agent comments with its identity, base revision and paths. Assign a confirmed GitHub account when useful. |
| `status: blocked` | Name the missing input, the issue or person it depends on and what would allow resumption. |
| `status: review` | Link the saved candidate and checks. Say what the reviewer or publisher should inspect. |

Replace the previous status at each transition. Keep the owner and agent
visible in comments when several people share an account.

## End a work session

If the work is complete, close the issue with the landed commit and the
observation that meets its acceptance criteria. For a documentation fix,
link the published section and report the result of following its instructions.
Use the [documentation standard](documentation.md) to choose the relevant
reader check.

If work remains, keep the issue open or link a separately accepted follow-up.
Save source in Git and verify that the next owner can recover the exact
revision. Record what passed, what remains uncertain and the first action
to take. Set the status that describes the remaining work, then [hand off
or release the paths](agent-coordination.md#end-a-work-session).

## Sources

The work item form draws on the issue and evidence practices of
[OpenClaw](https://github.com/openclaw/openclaw/blob/main/CONTRIBUTING.md),
[OpenCode](https://github.com/anomalyco/opencode/blob/dev/CONTRIBUTING.md)
and [Hermes](https://github.com/NousResearch/hermes-agent/blob/main/CONTRIBUTING.md).
For readiness and prerequisites, see the [Beads workflow](https://steve-yegge.medium.com/beads-best-practices-2db636b9760c)
and [GitHub issue dependencies](https://docs.github.com/en/issues/tracking-your-work-with-issues/using-issues/creating-issue-dependencies).
