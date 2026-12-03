# Owning two host values

When allocation can fail, reserve space for both values before moving either one. A successful constructor owns both inputs in argument order. A refused constructor leaves both with the caller. This is the ownership rule a Rust wrapper would need to return `Result<Pair<T>, (T, T)>`. The experiment checks the two-cell construction in the reference interpreter. For the implemented host interface, see the [owning Rust profile](../../../spec/SPEC.md#experimental-owning-rust-host).

Lean checks this rule against the existing Core interpreter. The constructor reserves a two-cell table before moving either input. With that table, both puts succeed. The proof applies to arbitrary Values payloads, including records with nested owners, and every reference allocator policy. A refused attempt increments the allocation-attempt count while leaving both inputs and the memory charge intact. Taking the two residents and releasing the empty table restores the original slots. Attempting to put a new value into an occupied slot preserves both owners. [Proof](HostPair.lean) · [Core reference operations](../../../Vive/Core/Reference/Operations.lean)

The ordinary checker admits the same constructor in library source. It checks whether the requested cell lies in a known vacant suffix of the table. Lean proves that a put certified in this way cannot refuse on any finite reachable reference-machine prefix. Both execution engines retain the source branches. The rule also admits increasing literal indices with gaps and compatible control-flow joins. A prepopulated table retains its ordinary refusal behavior. [Source constructor](../../../bench/resource/fresh-suffix.vive) · [Reachable-prefix theorem](../../../Vive/Core/VacantSuffixProof.lean)

## Joining two calls

Suppose two calls each need two cells and the allocator has room for two cells total. Each call owns its own two inputs. Lean evaluates both orders of the two complete calls. The earlier call succeeds. The later call returns both of its input values. The final memory charge, attempt count and combined success bit are identical in either order. To recover the correct owners, the caller needs an outcome for each child or a checked proof that the combined result determines both. The model covers these two orders. A scheduler and the synchronization of the native allocator have separate obligations. [Two-order theorem](HostPair.lean) · [Fork outcome analysis](../fork/README.md)

## Rust boundary

The reference payload has no Rust geometry, destructor, or pointer provenance. The proposed disposable host type needs a target-built nominal provider for those facts. Two different types with identical size and alignment still need their own drop glue. A Rust slot allocation must include both cell storage and occupancy flags in its layout. A successful reallocation invalidates every pointer derived from its old base, even if the numerical address stays the same. [Rust allocation layout](https://doc.rust-lang.org/std/alloc/struct.Layout.html) · [Reallocation](https://doc.rust-lang.org/std/alloc/trait.GlobalAlloc.html#method.realloc)

The first host profile keeps values on one thread. Rust can also forget an owner without invoking its destructor. A source resource that must close, settle or return to its caller needs a tracked Vive obligation, including an explicit transfer when the host assumes that obligation. The Rust wrapper can guarantee custody over each returning operation it executes. [Rust destructor guarantees](https://doc.rust-lang.org/std/mem/fn.forget.html) · [Vive resource rules](../../../std/resource.md)

## Check the constructor proof

Run from `core/` with the [pinned Lean toolchain](../../../lean-toolchain). The proof imports the reference operations directly.

```sh
lake build Vive.Core.Reference.Operations
lake env lean design/protocol-obligations/host-pair/HostPair.lean
```

Lean exits successfully without output when it checks the four theorems. Read `make_outcomes` for the two allocation paths, `into_parts` for recovering the inputs, `shared_quota` for the two possible orders and `occupied_keeps_both` for refusal at an occupied slot. [Proof source](HostPair.lean)
