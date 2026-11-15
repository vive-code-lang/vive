# Source-owned serial one-byte traversal composition

Eight independent literal histories use existing `for offset in 0..count`, a private Source `visit(edit cell:Bytes,logical:Index,...)`, and one-byte helper windows. The fixed replay at `2c32ee788` now passes Source/Core admission, Reference and native checks; see [qualification](QUALIFIED.json) and [status](STATUS.md). This is not generic Core walk<P> binding or a parallel traversal Plan. The existing mutable-byte provider and F03 retained-prefix/M11 write-before-Err policies are reused; these exact tapes and composition contexts are new.

Each iteration computes original logical=first+offset, checks it against parent length, then forms input[logical..logical+1]. Invalid bounds return Source Err7 before the callback, preserving earlier writes. No full-range preflight is substituted. visit loads cell0, stores prior+logical+1, and may then return Err19. Thus both original logical index and write-before-error are independently observable in the literal byte table. A width256 provider store refusal remains represented Err7 with no write, distinct from a Source trap or pre-callback bounds failure.

The packet includes nonzero first, empty count with invalid first, late bounds/prefix retention, written Err19, parent edit/extent reuse after callback refusal, post-write scalar trap, initial bounds refusal and callback width refusal. After Err19, flow1 writes201 at root0 and observes full parent length5, yielding519. Flow2 Small(guard3) traps only after a successful callback, preserving its byte effect while leaving result words unpublished. Other false pointer words retain distinct sentinels; value-root false zeros both outputs.

The separate native callback receiver below checks the frozen entry/order forecasts independently of these public results. Native prefix/suffix canaries are a separate physical observer obligation, not Reference evidence. The separate wrong-logical0 fault now Source/Core-admits with unchanged APIs, produces its independently specified wrong-byte table and fails the original oracle. The three static actors reject readonly-to-edit, stored-window and two-root shapes with S_VIEW. Original packet forecasts remain preserved in CASES.json. No descriptors escape, no new authority/provider/generic callback grammar, no concurrency, performance or theorem claim. Count/Index0..63/root length<=63 bound this finite packet only, not general count endpoint policy.

## Observe callback entries and returns

From a Linux checkout with GDB's Python support, a C compiler and Core's
pinned Lake on PATH, run

```sh
(cd core && lake build vive nativeC declarations)
python3 surface/tests/libraries/scoped-byte-traversal/callback_trace.py
```

Use `--report trace.json` to retain the observed backing offsets, physical
extents, logical arguments, result words and byte values at entry and return.
The receiver finds the window call in the Source-to-Core map and the
corresponding private function in emitted C. It builds that unchanged C
with debug information at O0 and uses GDB breakpoints. The existing native
host independently checks the public results and canaries.

At `c5db75ebd` both Surface call modes retained a real visit function in the
O0 executable. Clang 18 and GCC 13 each produced 11 visits across the eight
frozen cases per mode. Every pointer equaled the caller's original base
plus the supplied logical index, with length one. F03 visited only indices
2 and 3 before the parent returned Err7. In M11, the original byte at
index 2 had changed from 30 to 33 by the time the visitor returned Err19.
A width refusal entered the visitor but left 255 untouched. The two input
cases with no visits reached no callback breakpoint. As a negative control,
duplicating the width-refusing call preserved the public words, bytes and
canaries. The debugger recorded two entries and the original forecast failed.

These are observations at the debug build's actual function boundary.
The optimizer can inline the callback in other builds. The hand-authored
[Core visitor](../../../../core/bench/byte-windows/visitor.vive) exercises
the same partial-write policies using a constant setter and different
inputs. [Frozen Source forecasts](CASES.json)

The [saved callback traces](../../../../docs/artifacts/inventories/surface-byte-visitor-events.json)
include both compilers and the duplicate-call control. Inspect them from
a fresh checkout with these commands.

```sh
python3 scripts/artifacts.py restore surface-byte-visitor-events --from release
python3 .research-cache/evidence/pattern-in-scope/surface-byte-visitor-events-20261115/review_saved.py
```
