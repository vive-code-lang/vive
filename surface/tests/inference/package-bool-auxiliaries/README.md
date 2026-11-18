# Intrinsic Bool auxiliaries in package definitions

This packet predates the artifact-gate change. Existing Source/private template
checking already supports fixed intrinsic Bool parameters. This extension reuses
that checking and payload schema; it does not add declared-domain/helper/type
closures, modes, effects, owner/view transport, a native generic entry or an
instance key based on Bool values.

The six manual histories in EXPECTED.json choose maximum for an even first
input, minimum otherwise, with exact Count/Byte/private nominal instances and
one raw Count refusal. All exported wrappers have two scalar arguments; the Bool
is derived in Source. Use actual generated headers and preserve output sentinel
and canaries. Source-scheme and explicit monomorphic controls precede permission.

Existing all-T fixtures remain frozen. Adopt their formerly refused Bool actor
with an explicit additive note; unrelated unsupported auxiliary types/modes and
result contracts stay refused. No runtime or performance result is claimed yet.
