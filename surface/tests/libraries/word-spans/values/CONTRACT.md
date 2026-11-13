# Checked Words scalar reads

Candidate following #375. Remove mandatory provider wrappers for pure reads of
the existing synchronous, read-only builtin Words input. This adds no mutable
carrier, element-domain promise, allocator, runtime root or Core operation.

Use an existing explicit numeric-domain conversion around a direct projection:
`Value(input[index])` reads one word; `Count(input.len)` reads the element count.
The conversion checks the actual result against its named domain. Raw projections
are not Source scalar values: `return input[index]` and `x:=input.len` remain
unsupported. This deliberately follows checked host-word conversion rather than
inventing an implicit integer domain or treating a span as an array of Value.

Select only an exact incoming builtin Words/view binding in the normal checked
profile. A scalar, shadowing domain named Words, Bytes root, record field,
returned expression, stored view or arbitrary member spelling grants nothing.
Existing whole-graph module, capability, nonescape and provider rules still
apply. Existing helper-window calls may pass a checked child to a helper which
then reads that helper's incoming root. Do not introduce direct window values,
new import edges, chained indexing, or writable access.

An index is either a direct nonnegative word literal or an independently typed
numeric expression. Literal positions receive no public default domain; dynamic
positions retain their own nominal numeric domain and ordered evaluation. Check
the position before loading. Bounds failure traps, then selected-value conversion
may also trap; neither failure publishes scalar outputs. Length is in elements,
not bytes. Reading a high-bit or maximal word into the full Word domain succeeds;
reading it into a narrower domain traps. There is no eager scan of other elements.

Lower to existing checked `span.load` / `span.len` operations with ordinary frame
occupancy and trap cleanup. Preserve single evaluation, left-to-right operands,
prior provider effects, and child drop/parent restoration on every helper exit.
An out-of-range direct load is a modeled Source trap, not an invented ordinary
Err payload. Existing explicitly bound provider operations retain their ordinary
Err/Fault behavior. Core source, host ABI and reviewed source lock stay unchanged.

Freeze literal answers before implementation. Cover empty/last/absent positions,
nonzero host origins, maximal positions/words, narrow and positive domains,
unchosen large elements, helper-relative windows, parent reuse after a child,
and later arithmetic failure. Include Source refusals for raw projections,
non-numeric positions, unsupported roots/members and escape. Compare real
Surface → checked Core → Reference/native O0/O3 on fixed literal tapes; run
focused Source tests and normal check/API/context/editor commands. Keep first
failures, exact tool/compiler pins and owned-output cleanup. No syntax savings
alone establish whole-agent 2×, speed, size or general native correctness.
