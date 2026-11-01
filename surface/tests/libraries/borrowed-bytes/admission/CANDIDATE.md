# Normal read-only byte candidate

This is a frozen candidate, **not admitted normal Source**. The
[closed baseline](CLOSED.md) and [existing value identities](COMPATIBILITY.md)
remain historical controls. [Literal sources and expectations](candidate.json)
precede normal-profile implementation. Preserve the AV1 header and independent
window/error-payload controls; neither may be weakened to accommodate a loader.

Source availability and provider binding are separate. An incoming read-only
`view input:Bytes` needs no dummy Core provider. A Core prototype still requires a
fresh checked public interface and its admitted private binding. Existing domain,
sum and resource declarations named `Bytes` retain their value/owner identities;
qualified module names never fall back to a builtin. Normal value APIs remain
`scalar-0`; an API exposing an actual builtin view uses
`scalar-0-readonly-bytes`. Raw control and historical internal modes stay distinct.

The candidate admits one synchronous read-only incoming root per function,
explicit view annotations, whole-root forwarding to Source helpers and half-open
windows only at Core prototypes. It adds no mutable/stored/escaping view or
resource mixture. Provider outcomes must be named `Ok`/`Err` with the existing
bounded scalar field rules. Arguments snapshot in Source order; Core field names
determine placement. Input bounds and selected payloads, including ignored values,
keep their domain checks. Window preflight refusal must remain distinct from an
ordinary provider error payload and from Fault. Native false preserves outputs.

The first six unused-root cases deliberately allow inverted or out-of-extent
scalar values within their declared domains: an unused root performs no window
operation. The window corpus separately requires its ordered extent checks.
AV1's returned total span may exceed the provided bytes; the header decoder does
not promise packet completion. Resource identity and host/dependency neighbors
still need their own explicit freezes before qualification.

Qualification must use actual normal CLI, API/context, inline/shared emission and
provider-bound edit routes, including imported graphs. Check complete source and
provider revisions, stale-body refusals, unchanged file modes and no partial
products. Reuse the independent Reference/native observers, read-only guard pages,
output sentinels, wrong translations and exact declaring-module grants. Test
unsupported standalone/pure-batch targets explicitly. An API query, successful
inspection or Source check never substitutes for final Core/host admission.

Do not publish normal admission until both specifications and their shared
contracts deliberately describe the supported slice and the independent gates
pass. Retain failed runs and original literals. Whole-agent minimum 2×, further
improvement, native refinement and complete deployment comparisons remain open.
