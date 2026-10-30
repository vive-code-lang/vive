# Incoming scalar views and joined workers

Manual source review of original `6e4b56cf1469094d5a0a56952def59e8516387d6`, tree `6bcf7a28dcf8a2ada664b62ecbd664b66e518834`, against its sole parent `d1986974bcc4c0667d936144e650b39d4b1b824e`. The implementation adds a capture permission, defined by a private compiler predicate, for incoming references and slices of concrete scalars. It preserves the existing library view constructors, caller loan tracking and native borrowed descriptors.

Source `70f3943863523da73b6797ca7c42ebd404004ce1` changes only the theorem's two comment lines within the original five files. The final reviewed source carry `26c976ad9f2265609f4bb32c93d37516ea91f103` preserves all five images on published `a445d76ae12a82b79a12720d6c58a08547452beb`. Pair `45f6334f9b9029a82aaddb7297ad8896915bbdac` composes the earlier reviewed `f1dd` statements with that base's scanner register. It appends the Vector example after the 501 existing source entries. This note records those frozen source reviews; their public installation receipts are tracked separately.

The original change has five paths, 88 added lines and three removed lines. Its production changes are the private predicate in `core/Vive/Values/Parallel.lean` and an effect theorem in `core/Vive/Values/Check/Effects.lean`. The other paths add a normal Vector example and connect it to the maintained C caller. Source review found no concrete defect in that bounded change. This note records manual source review; the implementation owner's frontend and reference/native qualification is separate.

## What the compiler knows and what the library defines

| Responsibility | Compiler or runtime | Library or application |
| --- | --- | --- |
| Storage | `buffer<T>` owns an initialized prefix and its allocation. | `Vector<T>` is an alias of `buffer<T>`; `owned_vector.vive` chooses growth, public operations and error paths. |
| Views | `ref<T>` and `slice<T>` are borrowed types. Creation, returned origins and backing availability are checked. | `vector_slice<T>` defines a half-open interval, rejects reversed endpoints and returns `slice<T>@data`. |
| Joined sharing | The private rule admits original live incoming ref/slice formals whose element type is a concrete scalar. | The reader procedures and the choice to invoke them in parallel are ordinary application source. |
| Lifetime | The caller retains its loans during the synchronous call; native dispatch joins before returning or selecting an ordinary continuation. | The application releases its cell, slice, root reference and Vector after the call returns. |
| Representation | Existing const reference/slice descriptors and type-directed borrowed drop are reused. | No Vector-specific capture representation is introduced. |

The existing library declaration is:

```vive
proc vector_slice<T> in data:ref<Vector<T>> first:word end:word view?:slice<T>@data ok data first end view err data first end
```

Its body checks `first <= end`, calculates the count and invokes `slice.open`. The compiler interprets the declared `@data` origin and preserves the caller's backing relationship. The library supplies the interval API and its ordinary branches. `Vector` itself is defined by `type Vector<T> = buffer<T>` in `core/std/owned_vector.vive`.

## The actual source composition

`core/bench/concurrency/joined-scalar-views/vector.vive` initializes a two-word Vector, obtains a view and one element reference, then calls an ordinary helper:

```vive
ref.local root values
call vector_slice<word> root 0 2 view else release_root
slice.get cell view index else release_view
call read_pair view cell a b code else release_cell
drop cell
drop view
drop root
drop values
return ok
```

Here `cell -> view -> root -> values` means that each left-hand slot retains the right-hand slot. The caller keeps those links while `read_pair` executes. The helper receives `view:slice<word>` and `cell:ref<word>` as original live inputs and invokes:

```vive
parallel first_is view a | cell_is cell b -> both left_only right_only neither unstarted
```

The left worker reads the slice's first cell, and the right worker reads the supplied cell. With index zero, both refer to the same word. Their actual descriptor/reference slots are distinct, satisfying the existing whole-actual slot rule. The helper joins before returning to the caller's release sequence. Launch refusal selects the ordinary `unstarted` branch and returns code 255.

This is the precise role of the incoming restriction. A locally constructed view can become an incoming formal of a synchronous helper. Capturing the local directly still falls outside this exception. Incoming describes the current procedure's frame; it does not require ultimate host provenance.

The maintained C fixture checks the four reader codes 3, 1, 2 and 0, an out-of-bounds element before launch, and a forced `pthread_create` refusal. The Python harness exports the word-only public entry and links it in its existing optimized and sanitizer branches. These are source/control-flow observations. The owner's recorded executions remain a separate qualification.

The owner also supplied a targeted compiler-product control on ordinary published `6f7`. Re-linking its unmodified 248 nativeC and 118 vive objects matched the sealed ordinary tools, which rejected the mixed Vector. Replacing the two scalar modules admitted the positives and retained mutation and `ref<owner>` rejection. The owner reports matching C for the five study units and maintained mixed unit. This identifies the compiler products against the ordinary base; it adds no new runtime or timing result to the original execution records.

The archived receiver note preserves the original compiler recovery and replay inputs. Those original tools used the earlier 503 object cohort plus word-view and scalar changes, with 247 nativeC and 117 vive objects. The later ordinary-6f7 product mapping uses 248 and 118 objects. Their issuers and purposes remain distinct.

## Exact type boundary

`joinedBorrow` is private to `Parallel.lean`:

```lean
| .ref element | .slice element => element.isScalar
| t => t.isHostView
```

The existing `Ty.isScalar` accepts word and floating point; the precision enumeration contains binary32 and binary64. The admission site still checks the original argument-prefix index and declared liveness on entry.

The predicate's private visibility is an implementation detail. The admission condition does not test the enclosing procedure's visibility; the example chooses private helpers. The raw public host profile remains a separate restriction.

| Type or slot at the parallel site | Scope of the change |
| --- | --- |
| Incoming live ref/slice of word, f32 or f64 | Newly admitted through the private exception. |
| Incoming span/bytes/mutbytes | Existing host-view permission preserved. |
| Direct local or initially vacant borrowed-result formal | Outside the incoming-live exception. |
| Symbolic T, nested view/container or nominal record element | Outside the closed scalar classification. Existing alias normalization may already yield a concrete scalar Ty. |
| Same borrowed descriptor/reference slot supplied to both arms | Existing distinct-slot rule still rejects it. |

Global mobility, generic demand forwarding and worker fault/foreign restrictions are unchanged. A mobility obligation on T does not make an outer `ref<T>` or `slice<T>` mobile. The change defines no general sharing trait or permission for arbitrary rows, resource handles or container elements.

Ordinary ref/slice access is constrained by operation and type admission. These constructors have no separate read/write mode bit. Their reads do not grant an ordinary pointee-write operation. Scalar overwrite uses `fresh`/availability checks; owner and buffer mutation use their existing availability guards. Call transfer checks and returned-origin rebasing remain unchanged.

## What the theorem establishes

`Check.retained_buffer_excludes_writes` observes a slot and a retained root:

```lean
found : s[holder]? = some state
ownsLoan : state.retains root = true
```

It proves that the checker cannot return a proposed successful edge pair for exactly three operations: `reserve root stop`, `exchange root first item`, and `copyFromSlice root first stop source`. The proof derives `hasLoan` from the observed retaining state and reaches the existing `need`/availability rejection. It adds no runtime guard.

`copyFromSlice` reads its source slice and writes the destination buffer root. The theorem concerns those three checker outcomes; it does not quantify over all writes, calls or foreign effects, or prove physical alias identity. It requires neither a buffer-typed premise nor a reachable-state premise, so its statement must also be distinguished from a whole-program memory-safety theorem.

`retains` recognizes borrowed, child, alternative and paired matching origins. The new premise therefore covers those forms directly when satisfied. The older `BorrowPath` theorem describes chains of explicit borrowed edges. Existing bounded-child access rules remain separate; whole-root protection does not imply a ban on every disjoint-child operation.

## Existing native and host boundaries

The reviewed baseline backend already represents a word reference as a typedef of `const uint64_t *`, and a slice as `vv_slice { const void *data; size_t len; }`. Worker formals and frames hold const pointers to the descriptor/reference-slot objects. Their addresses remain live through the synchronous join. There is no descriptor restore-by-copy and no storage disposer for these borrowed types.

Outer `restrict` qualifies access through the slot pointer; it does not establish disjoint backing arrays for separate read-only views. The checked permission and backing lifetime still matter. Fault cleanup is type-directed, and the existing worker admission policy still applies. The bounded source inventory found no concrete capture/disposal obstruction in the paths it reviewed; it does not add an executed native or race-safety result.

The raw public host whitelist remains the existing word and span/bytes/mutbytes profile. Typed refs/slices are not added to that profile. The example enters through word inputs, owns its Vector inside Vive and lends views to private helpers. The separate owning exporter still rejects parallel programs. No host ABI, runtime, native representation or standard-library source is changed by the five-path donor.

For DefraDB, the immediate application is reading scalar IDs, offsets and floating-point score columns in parallel. Shared access to rows, cursors and transaction handles remains a separate language and library question. The demonstrated boundary is concrete: library code constructs the views and chooses the algorithm; the compiler classifies admissible captures, retains loan relationships and enforces the joined lifetime.

## Source anchors

- [Parallel.lean](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/Vive/Values/Parallel.lean#L132) — private classification and incoming-live admission.
- [IR/Declarations.lean](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/Vive/Values/IR/Declarations.lean#L69) — scalar, host-view, borrowed and owning classifications.
- [Check/Effects.lean](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/Vive/Values/Check/Effects.lean#L273) — exact new theorem; earlier branches contain the existing guards.
- [Loans.lean](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/Vive/Values/Loans.lean#L18) — retained origins and `hasLoan`.
- [owned_vector.vive](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/std/owned_vector.vive#L6) and [slice.vive](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/std/slice.vive#L5) — alias and library constructor.
- [vector.vive](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/bench/concurrency/joined-scalar-views/vector.vive) — complete ordinary source example.
- [CLayout.lean](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/Vive/Values/CLayout.lean#L42), [CLayout/Types.lean](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/Vive/Values/CLayout/Types.lean#L128) and [values.h](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/runtime/values.h#L146) — borrowed native representation and drop.
- [Native/Instructions.lean](https://github.com/vive-code-lang/vive/blob/70f3943863523da73b6797ca7c42ebd404004ce1/core/Vive/Values/Native/Instructions.lean#L145) — frame, launch, refusal and synchronous join.

