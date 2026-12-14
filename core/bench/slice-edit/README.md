# Mutable slice resident visits

`slice_first_mut`, `slice_last_mut` and `slice_get_mut` call a visitor with the existing resident. `slice_iter_mut` and `slice_iter_mut_rev` call it once at each index in forward or reverse order. The visitor returns its current resident and state on both ordinary exits. A refusal stops the walk after restoring that resident, so previous edits remain visible. Bounds are relative to the current child, including after another split. An invalid index never invokes the visitor.

`edit.call` parks the root, translates the checked index and gives the resident to an ordinary procedure. The procedure can update a field, settle the original owner or install a replacement without constructing a temporary resident first. Its resident and state must be live on both ordinary exits. A shared read on the root must close before an edit. The visitor is synchronous. Rust can return an exclusive reference or an iterator holding disjoint mutable references; Vive exposes these operations through a scoped visitor.

The reference implementation takes one value from the compaction cursor and keeps the returned value in the same slot. The checker records the resolved handler, child bounds, element index and state arguments for the generated worker. Generic specialization carries the selected handler forward. The nonfaulting native worker passes the initialized slot to that handler after checking the child's extent and index. A faulting worker retains the cursor so the callee releases the selected owner and the caller releases the other parked owners. The bounds proof covers word-address translation and the cursor proof shows that both neighboring regions keep their original values.

A read of one child can stay live while a checked worker edits, reverses or splits the other child. The checker tracks the bounds granted by the split. The same-child path still rejects. The receiver switches direction, checks empty and invalid cuts, and observes edits on ordinary refusal. Set `CC` to a compiler with ASan and UBSan and run `python3 bench/slice-edit/check_sibling_views.py "$PWD" /tmp/vive-sibling-views` from Core. [Source](sibling.vive) · [Replay](check_sibling_views.py) · [Raw programmatic input](ChildClaims.lean)

See the [word visitor](probe.vive) for a callback with two `edit` parameters.
The [owner visitor](owners.vive) opens the resident with `with edit`, allocates
a replacement before releasing the old owner and restores the current fields
on either exit. In the [sibling probe](sibling.vive), changing the selected
action from `Action::Edit` to `Action::Reverse` or `Action::Nested` reverses
or splits the destination while the source stays borrowed.

## Run the replacement and refusal checks

From `core/`, run `lake build vive nativeC nativeOwn referenceCases declarations` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
lake env python3 bench/slice-edit/check.py "$PWD" "$out/visits"
python3 bench/slice-edit/check_sibling_views.py "$PWD" "$out/siblings"
python3 bench/slice-edit/check_bound_chunks.py "$PWD" "$out/chunks"
python3 bench/slice-edit/check_owning.py "$PWD" "$out/owning" "$(git rev-parse HEAD)"
```

The [edit provider](host.vive) and the sort provider re-export the
[constructor, push and pop](../slice-bound-sort/words.vive) for the same
word vector. The edit provider binds its private handler and exports the edit
operation. The [Rust client](host_client.rs) uses all four through `Words`.

In the native, fatal ASan/UBSan and Rust 1.88 comparisons on `7a32dd4a`, based on public `838409f2`, 4,416 ordinary histories released 33,264 original owners. The visitor ran 1,624 times and installed 812 replacements. All 80 physical replacement-allocation denials and 21 setup denials matched the expected original identities and complete final images. The reference interpreter repeated 74 histories. Both the checker and the C exporter reject discarding the resident, calling foreign code directly, passing the owning buffer as a child, and editing during a live read. In the focused fault case all four owners were released once. The selected owner was released first, then the other three parked owners.

The measured region includes the outer split and the visits. Setup and the final-vector fold are outside it. All 24 result digests matched Rust across 4,096 and 65,536 elements, full and half slices, three traversal orders and two element types. The figures below are Callgrind guest instructions on the full 65,536-element input.

| Visit order | Vive words | Rust words | Vive owning elements | Rust boxed words |
| --- | ---: | ---: | ---: | ---: |
| Forward | 65,572 | 65,584 | 524,307 | 327,707 |
| Reverse | 69,670 | 69,688 | 524,311 | 393,244 |
| Index, stride 17 | 655,386 | 655,390 | 983,065 | 720,923 |

The original cursor lowering took 589,846 instructions for reverse words and 1,048,602 for reverse owning elements. Changing the loop counter made both slower. Passing the selected slot directly recovered the word result. Vive owning descriptors still cost more than Rust's boxes on all three measured walks.

The checker resolves the generated worker and its callback in the final module scope. This matters when two modules use the same private procedure name. In the dynamic word visitor at 65,536 elements and a half split, the intermediate compiler took 294,933 guest instructions in reverse order and 426,007 at stride 17. The corrected compiler and its original control took 131,107 and 327,705 respectively. Renaming the unused sibling changed the intermediate object and restored the original counts. All recorded digests agreed. These counts cover the marked visitor, independently of the table above.

The ordinary Rust owning client calls the generated `Words` handle. Each of its Clang release and fatal ASan/UBSan builds checked 672 calls on the baseline receiver, including 277 handler refusals with committed edits and 72 invalid cuts. The same handle accepts another push after a refusal and can release its contents normally. [Rust client](host_client.rs) · [Owning API](host.api) · [Receiver](check_owning.py)

[Library](../../std/slice_edit.vive) · [Bounds and restoration proofs](../../Vive/Core/ExclusiveSliceBounds.lean) · [Owning replacement visitor](owners.vive) · [Faulting visitor](exception.vive) · [Checked fault cleanup](Fault.lean) · [Rust ownership replay](check.py) · [Counted comparison](profile.py)
