# Owning-host provider contract

A provider lets a Core container own an opaque Rust value `T`. Core checks
which operation may move, borrow or dispose of the value. The provider
supplies its representation and runs its destructor. Start with the
[Queue and Pair recipe](README.md#standalone-queue-and-pair-example) to see a
complete caller and [provider implementation](../../examples/host_owned/provider.rs).
The [Core host specification](../../spec/SPEC.md#vc-013) defines the language
boundary. This guide describes what the host must supply for `nativeOwn`.

## Register the type

Each [metadata row](README.md#bind-a-provider) grants authority to dispose of
one `opaque` declaration in its canonical declaring module. The
[grant checker](../../Vive/Core/HostOwned.lean) requires a unique declaration,
a Rust type path, a nonzero size divisible by the power-of-two alignment, and
a valid C symbol for drop. The [attachment proof](../../../proofs/lean/ViveProofs/Typing/Producer/Configurations.lean)
identifies the matching declaration for each grant and shows that only the
requested bindings change. The path can name an external crate or a type
such as `crate::doc::Doc`. Build the wrapper against that exact type and link
the provider artifact from which you read its target size and alignment.
The [renderer](render_rust.py) emits Rust assertions for these numbers. The
provider author is responsible for the identity of the linked drop shim.
Matching layouts alone cannot establish that a shim can destroy a particular
Rust value.

The generated bindings require `T: Sized + Unpin + 'static` and nonzero
size. `String` and `Vec` fields can move with their containing value. Pinned
data, address-dependent values and values borrowing short-lived storage fall
outside the profile. A destructor can observe its current address even for an
`Unpin` type. The native worker can move the representation between a caller,
a local and a heap cell, so transient addresses cannot identify a value.

Vive can move a host value or release it through the registered shim. It
cannot construct the value from parts, inspect its fields, hash it or compare
it. The owning profile excludes inline opaque record fields, protocol
resources, fallible finalizers, reachable faults and foreign leaves. It
rejects reachable floating arithmetic and conversions that require checking
the caller's floating-point environment. An environment failure would require
returning all input owners, which the method's ordinary exits may be unable
to express. Transport of floating-point bits is admitted. These restrictions
apply to the selected method and its callees. [Admission](../../Vive/Core/Native/HostOwning/Admission.lean) ·
[Worker emission](../../Vive/Core/Native/HostOwning/Worker.lean)

## Allocation and disposal

Export the following C functions from the provider. Replace
`TYPE_SPECIFIC_DROP` with the drop symbol from the metadata row for each type.
The exporter reports a conflict if the symbol collides with a generated raw
method, typed method, control disposer or C entry point `main`. If any method needs the
[frame runtime](../../runtime/runtime.h), its declarations also reserve
their names across the owning bundle.

```c
void *vive_host_allocate(size_t bytes, size_t alignment);
void vive_host_deallocate(void *data, size_t bytes, size_t alignment);
void TYPE_SPECIFIC_DROP(void *initialized_value);
```

| Operation | Required behavior |
| --- | --- |
| Allocate | Return a uniquely owned block of the requested size and alignment, or null on refusal. A failed growth retains the old allocation and all its residents. |
| Deallocate | Free the block through the original allocator with its original size and alignment. After a successful growth the [storage implementation](../../runtime/host_owned_storage.h) derives the data and occupancy flags from the new allocation. |
| Drop | Call `drop_in_place::<T>` on the aligned, initialized resident. Padding may be uninitialized. A move copies the representation and clears the source occupancy flag, transferring the obligation to drop. |

These functions must return without unwinding through C. A provider panic
aborts the process. The drop shim has no recoverable error result. The
generated owner implements `Drop` through its native disposer. Rust permits
`mem::forget` to leak this owner, so an API that requires eventual completion
of a protocol cannot rely on the disposer running.

## Thread transfer

Passing `--thread-neutral-provider` asserts that the allocator can allocate
and release a block on different threads, and each shim can drop its value on
any thread permitted by `T`. Check allocator state and destructor dependencies
before passing this flag. The example uses `std::alloc` and an atomic drop
counter. A thread-local allocator handle would require a different provider.

The generated control carries `PhantomData` for the host types it transitively
owns. Rust permits the control to be `Send` only when each of those types is
`Send`. A `Cell` marker keeps each control `!Sync`. The flag conveys the
allocator and drop assumptions that Rust cannot check across the C boundary.

## Entry outcomes

The raw C entry and the private typed entry use the same checked worker.
Read `methods[].slots` in `manifest.json` to determine which values are live
on each exit. The Rust renderer uses the typed symbol and constructs a tuple
from the declared outputs. [Receiver and tuple examples](README.md#select-the-rust-methods)

| Status | Who owns the values after the call? | Safe Rust method |
| --- | --- | --- |
| 0, raw preflight rejected | The caller still owns every input. The worker did not run. | The enum declares `NoTransfer`, but the generated method aborts on an unexpected typed status, including zero. |
| 1, worker refused | The caller receives the slots in `err`. An incoming value absent from `err` may already have been stored or dropped. | `Call::Refused(tuple)` |
| 2, worker succeeded | The caller receives the slots in `ok`. | `Call::Success(tuple)` |

A mutable receiver is updated in place on both worker exits. A returned loan
borrows its exact shared receiver. The resident stays in heap storage while
the worker uses a copy of the receiver's descriptor. A read-only `bytes`
formal accepts an incoming `&[u8]`, including an empty slice or an interior
subslice. The worker reads through a pointer and length in one `vv_bytes`
descriptor. The payload remains borrowed on both exits and cannot be stored,
consumed or returned as a fresh view. Mutable byte views and other slices are
outside the owning profile.

## Call with reusable slots

Use `slots::on(&mut owner)` for receiver methods or `slots::Access::<Owner>`
for associated functions. The renderer emits these methods when there is at
least one owning argument or result other than the receiver, the method keeps
its receiver and the method does not return a loan. Pass a separate
`&mut Slot<T>` for each owning argument or result. For example, given a
queue with room and a value to insert, one slot can serve as the input to
`push` and then the output of `pop`.

```rust
use api::slots::{on, Slot, SlotCall};

let mut item = Slot::new(host::value(1));
assert!(matches!(on(&mut queue).push(&mut item), SlotCall::Success(())));
assert!(!item.is_live());
assert!(matches!(on(&mut queue).pop(&mut item), SlotCall::Success(())));
host::check(item.get().unwrap(), 1);
```

`Slot::empty()` supplies vacant output storage. `get` and `get_mut` borrow a
live value. `take` moves it out, leaving the slot vacant. Dropping a slot
disposes of its live value. A slot inherits its element's thread restrictions.

The wrapper checks the expected live or vacant state before entering C. For
example, passing a live slot to `pop` returns `SlotCall::InvalidState` before
the worker can replace it. `Success` and `Refused` set the occupancy of every
slot according to the declared exit and return the scalar results. Check the
slot after a refusal before retrying. Typed status zero aborts here as well.

## Direct C calls

Use the raw symbol from the manifest when implementing a C caller. Raw
preflight checks object ranges, alignment and exclusive aliases before it
reads descriptor fields. It checks the extent of each borrowed payload for
address overflow and overlap with nonshared argument objects. Two read-only
arguments may overlap. A zero-length payload may have a null pointer. The
caller still has to establish pointer provenance, readable initialized input
objects, writable output storage and the correct nominal type of every live
value. Keep borrowed payloads readable and unmodified throughout the call.
They must be disjoint from all storage that a mutable or consumed owner can
write or release, including its backing allocations.

The hidden typed symbols are private to the generated wrapper. Rust locals
and references supply the required size, alignment, lifetime and exclusive
access. The wrapper detaches owned inputs with `ManuallyDrop` and recovers
the declared outputs without an intervening operation that can panic. Worker
bounds and occupancy checks still apply. Some typed entries mark a mutable
control pointer `restrict` and stage its descriptor in a local. Setup and
writeback access the original control, while the worker operates on the
local and its backing. The backing must be disjoint from the receiver's
inline storage even if that receiver is a subobject of a larger allocation.
An unsafe caller of a hidden symbol must establish these properties for the
entire call. Link the wrapper, provider, layout and native units from the same
generation. [Raw and typed entry generation](../../Vive/Core/HostOwnedExport.lean)
