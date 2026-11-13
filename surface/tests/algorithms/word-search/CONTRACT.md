# Provider-free word search policy

Exercise delivered direct Words projections with an actual Source-owned binary
search policy, including unsigned maximal words, duplicates and nonzero host
origins. The public result is `Missing(lower,upper)` or `Found(lower,upper)`;
both indices are relative to the selected span. Lower is the first position not
less than the key; upper is the first position greater than it. Empty spans and
misses are successful ordinary Missing outcomes, not traps or host refusals.

The selected span is sorted by unsigned word order. This is an explicit workload
precondition; neither the Words type nor this program checks or proves sortedness.
There is no input mutation, allocator or required Core provider declaration.
Keep source domains for keys and positions distinct despite equal full-word
representations. Use overflow-safe midpoint arithmetic and ordinary while/helper
semantics. No language grammar, admission, numeric default, Core operation, ABI
or specification-edition change is needed.

Freeze manual literal answers before Source implementation. Execute the existing
Core stdlib lower_bound/upper_bound through a small public outcome adapter, then
compare the Source-owned policy through real checked Core, Reference and native
O0/O3 in both requested call routes. Preserve complete output tags/indices and
unchanged backing. Treat repeated routes as comparisons over the same sixteen
histories, not new independent answers. Keep full original words, empty spans,
duplicate edges and nonzero origins. Source API/context checks must show no
provider dependencies. Retire owned executables after consumers finish.

This is a practical composition qualification, not a selected new search backend,
performance result, proof of sortedness, native theorem or whole-agent token win.
Existing optimized Core remains the control; do not weaken it to inflate savings.
