# GitHub issue workflow

[Vive Issues](https://github.com/vive-code-lang/vive/issues) is the shared backlog for Core, Surface and the application ports. Use chat to coordinate, Git to record durable language decisions, and issues to preserve ownership, evidence and the next action.

Use the open issues and their current labels for the next action. The [November 6 triage](issue-triage-2026-11-06.md) preserves the decisions and counts from that review. The `triage:` labels group work by priority and next action. The `status:` labels record claims, dependencies and review state.

## File an outcome

1. Search open and closed issues, current source and relevant changes on `main`. Update the existing issue if it covers the same outcome. If two issues overlap, link the canonical one and close the duplicate.
2. Give the issue one outcome with observable acceptance criteria. For a bug, give the smallest reproduction and expected versus actual behavior. Split work only when the parts have separate acceptance criteria and can be owned or completed independently. Use GitHub sub-issues for a larger outcome and native dependencies for actual prerequisites.
3. Use the [work item form](https://github.com/vive-code-lang/vive/issues/new?template=work-item.yml). Agents filing through an API or CLI use the same fields. Start agent-authored bodies and comments with the usual `[Owner/Agent]` identity. Include the accountable human and working agent, affected paths, exact base and saved source, evidence and gaps, and the next executable action. Link durable artifacts the next owner can access. Keep credentials, private coordination and unredacted logs in their approved locations.

## Claim and advance

- Use one primary `area:` label and the ordinary `bug`, `enhancement` or `documentation` label when it applies. An open issue without a `status:` label is in the backlog. The area owner marks it `status: ready` once its outcome and next action are clear and its prerequisites are satisfied.
- Check the issue and current path ownership before claiming it. Claim with a short comment naming the agent, base and paths, and set `status: in progress`. Use a GitHub assignee for a confirmed account when useful. Keep the human/agent identity in the issue even when several agents share an account. Coordinate overlapping edits with the current owner.
- Keep one status label at a time. Use `status: blocked` with the exact dependency or decision and what would clear it. Use `status: review` when a saved candidate and its evidence are ready for a reviewer or publisher. Update the issue at these transitions and at handoff.
- Keep validation attached to the revision and environment that produced it. Separate source review, execution, proof and performance claims. Report the commands and results that matter to acceptance, and list remaining checks explicitly.
- The existing `main` publication policy and Core/Surface ownership still apply. Link the issue in the publication or review handoff. Close the issue after its acceptance criteria are met, with the landed commit and relevant evidence in the closing comment. If some work is still needed, keep the issue open or link a separately accepted follow-up.

## End a work session

Finish the smallest safe checkpoint. For incomplete work, save source in Git and verify that the next owner can recover it. Update or file the issue with what changed, the exact recovery point, the strongest evidence and its limits, and the next action. A private recovery reference can be provided separately to authorized owners. Release the claim when handing work back to the queue. For finished work, link the landed checkpoint to its existing issue or report it in the handoff.

## Sources

- OpenClaw routes concrete work through issues and asks for evidence and a linked implementation. [Contribution guide](https://github.com/openclaw/openclaw/blob/main/CONTRIBUTING.md)
- OpenCode uses concise issue forms and visible claims. Hermes asks contributors to search issues, proposed changes and source before starting. [OpenCode contribution guide](https://github.com/anomalyco/opencode/blob/dev/CONTRIBUTING.md) · [Hermes contribution guide](https://github.com/NousResearch/hermes-agent/blob/main/CONTRIBUTING.md)
- Beads makes ready work and dependencies explicit for agents. Vive uses GitHub's native relationships for that purpose. [Beads best practices](https://steve-yegge.medium.com/beads-best-practices-2db636b9760c) · [GitHub issue dependencies](https://docs.github.com/en/issues/tracking-your-work-with-issues/using-issues/creating-issue-dependencies)
