# Checked Bytes scalar projections

Extend delivered direct Words projections to existing exact builtin Bytes roots:
`Byte(input[index])`, `Count(input.len)`. Require explicit numeric domains and the
normal Source profile. The selected loaded byte/count receives its actual domain
guard; other bytes are not scanned. Raw projections remain non-values. Literals
are unsigned word positions, not a new default domain; dynamic indices have their
own independently determined numeric domain and evaluate once before the load.

Allow existing explicit `view input:Bytes` and `edit input:Bytes` capabilities.
Reading an edit root observes a scalar snapshot; it does not manufacture a
readonly descriptor, grant another mutable alias or weaken existing call-local
reborrow rules. Core already accepts bytes.load/bytes.len on bytes and mutbytes.
Preserve both physical carriers and each selected API/access profile. A readonly
root MUST NOT satisfy an edit formal. Existing windows/helpers/modules retain
their own complete authority checks; no new graph permission is introduced.

Select exact builtin identity only. Nominal Bytes, Words, host fields, arbitrary
members, returned descriptors and stored/escaping roots gain no new capability.
Existing Words projections and emitted contracts remain compatible; raw/internal
byte experiments receive no new intrinsic permission. Keep scalar/record fields
named len ordinary. Generalize shared projection machinery without changing the
old Words behavior or choosing storage widths/default integer types.

Bounds failure and selected-domain failure take modeled Source traps with no
output publication. Reading before a write preserves the old scalar snapshot;
reading afterward sees current bytes. Refused checked stores do not write;
write-then-Err retains its writes and exact error, including zero. A later read
guard/trap does not roll back successful writes. Existing readonly loans and
helper windows must release their children on success/trap before parent reuse.

Freeze literal outputs, final bytes, Source/API/refusal expectations before code.
Include zero/max bytes, empty/absent/maximal positions, narrow/positive domains,
lengths, helper-relative and nested windows, mutable snapshots, ordinary store
refusal, error zero and post-write traps. Preserve Result Ok0/Err1 separately
from named Change Refused0/Changed1. Exercise actual Source → checked Core →
Reference/native O0/O3 in both routes, plus normal API/context/edit and exact old
Words Core/API comparisons. Do not count route replays as independent answers.

No Core instruction, source implementation, host ABI, allocator, source-lock or
mandatory runtime change is selected. No timing/size, universal copy-elision,
whole-agent2x, rollback, lifetime proof or general native theorem follows.
