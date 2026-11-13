# Search as a reusable Source library

Vendor `std/search.vive` with your project. `lower` returns the first index whose
word is not less than the key; `upper` returns the first greater index. `bounds`
returns `Found(lower,upper)` or `Missing(lower,upper)` with equal insertion indices.
Indices are relative to the supplied span. An empty span succeeds with Missing0,0.
The selected span **must already be sorted by unsigned word order**. This is a
caller/workload precondition, not a checked sortedness type or validation scan.

```vive
module client;
import std.search as s;
pub find(view input:Words,key:s.Value)->s.Bounds {
  return s.bounds(input,key);
}
```

Pass an existing checked half-open window for a subrange. Surrounding unselected
words need not be sorted. The [three-module client](client.vive) shares std.search
directly and through [a policy module](policy.vive), retaining one canonical
Bounds/Index/Value identity. Explicit readonly roots, checked frames, private
helper visibility and existing full-word transport remain. No implicit package
search or new numeric default is introduced.

[Inputs and policy](CONTRACT.md) were frozen at `0db93fa4d`. The exact sixteen
original word-search literals are reused at their pinned Git/blob identity;
lower/upper scalar checks project those same literal indices. Eight additional
manual window histories cover relative origins, duplicates, empty children,
maximal words and invalid/oversized geometry. These are **24 underlying literal
histories**, with additional scalar route comparisons.

The first actual producer exits 0/report passes: **57 successful commands,
112 Reference / 224 native observations**, both ordinary Source call modes and
GCC O0/O3. Counts split into reused bounds32/64, reused lower32/64, reused
upper32/64 and new windows16/32. Full outcome tags/indices and immutable backing
match; native trap outputs preserve sentinels. The independent typed word-tape
consumer retains every native observation, including surrounding canaries. Four
separate real C controls verify it accepts a correct literal and rejects a wrong
last word, a write outside the selected span and output publication on a trap.
These controls are not additional search histories.

All sixteen owned shared libraries retired after the producer exited:
239,168 logical / 262,144 allocated bytes. No Rust outputs. Producing base
`0db93fa4d` plus captured module/test files and prebuilt Core identities is not
clean-commit or fresh-Core qualification. Raw packet:
`/tmp/vive-stdlib-search-395-1113` with cleanup and sibling process receipts;
observer controls use `/tmp/vive-stdlib-search-observer-395-1113.*`.
Immutable retention is pending.

```sh
python3 surface/tests/stdlib/search/check.py /tmp/vive-stdlib-search \
  --lake /path/to/lake --cc gcc
```

The producer retains generated products; retire its native libraries after the
process and downstream consumers finish. Both specs were reviewed under existing
S-MODULE-011, outcome and readonly span rules; no language grammar, compiler,
Core operation, ABI or review-lock change. Paired check exits 0. The original
optimized Core search and its measured limits remain controls; packaging a module
establishes no sortedness/native theorem, speed, size or whole-agent token win.
