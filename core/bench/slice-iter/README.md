# Shared slice iteration

`slice_iter` creates a double-ended position anchored to the exact slice descriptor supplied by its caller. The two indices count the unread interval. Either end can return an original element reference or skip a requested number of elements in constant time. An excessive skip exhausts the iterator. Cloning the position copies its indices. An element reference or unread subslice can outlive either position while the original descriptor remains live. [Library](../../std/slice_iter.vive)

The checker rejects a position used with the wrong slice, dropping a source while its iterator or a returned element remains live, and constructing a private position outside its module. On both GCC 13 and Clang 18, 2,498 Rust cases and 2,528 native histories exercise the ordinary and instrumented library. The native instrumentation compares the actual address read with the resident payload. Each host checked 3,243 returned views, 1,241 borrowed resident addresses and 56 Reference runs. A second client exercises unsettled elements, with 72 stock cases, 360 native custody histories and 33 Reference runs. The Lean proof covers the checked skip arithmetic and the actual Reference borrow, including exhaustion without an allocation or transfer. [Client](probe.vive) · [Mandatory resources](held.vive) · [Proof](Iterator.lean) · [Conformance harness](check.py)

## Resident traversal

The fixture builds its inputs before starting the clock. Each visited word or owning payload is compared with a borrowed resident at the middle of the input. The digest depends on that comparison. Workloads visit both ends, skip elements, or exercise the cloned position and unread suffix. The 768 untimed executions agreed with the independent integer model, 64 small cases also ran through Reference, and all 64 timed-shape allocation controls recorded zero allocation or release calls during traversal. [Vive workload](traversal/workload.vive) · [Rust workload](traversal/stock.rs) · [Measurement driver](traversal/measure.py)

Run `python check.py --sanitize` for the custody checks and `python traversal/measure.py --out /tmp/vive-slice-iter` for the untimed benchmark controls.
