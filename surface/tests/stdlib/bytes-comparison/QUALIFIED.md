# Provider-backed bytes comparison

Six independent [histories](CASES.json) run through the ordinary public
[Source client](application.vive) over host-supplied byte roots. The client
fills windows through the facade's own fill and queries the provider-backed
equal and compare members: identical fills, a differing prefix, a
length-ordering pair with a shared prefix, an empty pair, and both unsigned
boundary directions. The third tuple word is the compare order code; the
fourth is a mode-local evidence mask. The Case expectations record the final
backing bytes including the untouched canary suffix.

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned byte_equal and byte_compare readonly prototypes with exact left/right byte formals before the client was authored |
| Preparation probe | 0 for both emitted Core modes and six byte-tape rows; the adopted facade was reconstructed from the validated draft after the graph-authority blocker resolved |
| Corrected focused run | 0, twenty-nine methods, 4.594 s, including the leaf-profile gate matrix (16 tests) and the sibling/diamond suites |
| Reference | 0, twelve observations (six histories across inline and shared) through the byte-tape harness (surface/tests/libraries/byte-values/Reference.lean), because the word-tape Reference cannot drive Bytes formals |
| Native | 0, 24 observations through inline/shared x O0/O3 via the byte-tape native route, canary prefix/suffix intact |
| Cleanup | Temp staged projects and ELFs retired per the harness |

The frozen fixture is at `534a7da56`. The tested Source, facade and test
files are recorded at that revision. The Core tools were built from `bc6e03264`;
the Surface compiler additionally carries the leaf-profile change at
`1588fa3ff` (built from the working tree carrying that commit), so the
byteProviderLeafDAG admission is part of the checked frontend rather than
the older pinned tools. The standalone Source check exits 0 only with
`--core-library core/std/byte_order.vive --core-query compiled`; the
composed-graph gate is the byteProviderLeafDAG profile (S-MODULE-010
extension, 1588fa3ff). The nullary Err arms are unreachable for this checked
provider; Reference allocations are zero, and the native observer checks
outputs and backing rather than allocation counts. An independent blind
derivation matched all six frozen rows and the final byte arrays before the
graph blocker resolved; the Sol audit independently reproduced the rows and
demonstrated the original graph narrowing that this profile resolves. These
finite tests do not broaden provider authority or establish database parity.
