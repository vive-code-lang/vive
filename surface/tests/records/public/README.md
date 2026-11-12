# Public copyable records for Surface modules

The [contract](CONTRACT.md) and [literal packet](CASES.json) are frozen before
implementation. Root adopts closed public fields, canonical nominal identities,
imported constructors/read projections and explicit Source-only record helper
signatures. Selected record APIs use ordered `records` tables and transitive
public field domains; selected scalar APIs omit body-only record dependencies.
Native record entry selection rejects S_ENTRY; scalar wrapper ABI is unchanged.

Five existing scalar histories are explicit reuse. Private domain/child exposure
and private helper access reject S_VISIBILITY; equal-shape foreign records reject
S_TYPE. The earlier private-Pair public-input case remains rejected, with explicit
S_UNSUPPORTED→S_VISIBILITY adoption; preserve its old CASES. All execution is
UNRUN at this freeze. No public/native record ABI, resource/outcome/host/loan/generic
field, mutable projection or efficiency/proof claim is introduced.
