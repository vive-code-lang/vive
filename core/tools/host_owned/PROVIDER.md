# Owning-host provider contract

This contract describes the trusted metadata and Rust obligations required by the owning exporter. The host grant binds one canonical declaring-module/type pair to one Rust type,
target size/alignment and monomorphized drop symbol. The Rust type path may name
an external crate or `crate::...`. Build the final wrapper and linked provider
against that exact nominal type on the same target. Equal geometry does not
establish type identity. Metadata is a trusted host assertion, not authentication
of an arbitrary object or proof of Rust validity.

The initial profile admits `Sized + Unpin + 'static` values of nonzero size.
Values may contain ordinary Rust owners such as String and Vec. They must remain
valid after a Rust move; pinned/address-dependent and borrowed values are outside
this profile. Opaque values cannot be packed, projected, hashed or compared in
Vive. Inline opaque record fields, resources/fallible finalizers, reachable Fault
and foreign leaves remain rejected.

`Unpin` permits movement; it does not prevent a destructor from recording its
current address. Typed entries may use caller storage directly instead of a C
wrapper local. Transient places are not stable value identities, and this profile
does not promise equality of arbitrary address-observing host callback traces.
Move validity and checked custody do not establish placement-insensitive behavior.

Provide these non-unwinding C symbols in the final host link:

```c
void *vive_host_allocate(size_t bytes, size_t alignment);
void vive_host_deallocate(void *data, size_t bytes, size_t alignment);
void TYPE_SPECIFIC_DROP(void *initialized_value);
```

The owning exporter rejects a granted drop symbol that matches a raw method,
typed method or native control disposer defined in the same package. It reports
the conflicting symbol before writing the package.

Allocation returns a uniquely owned block with the requested size/alignment or
null for ordinary refusal. Deallocation uses the matching original Layout tuple
and allocator. A failed growth retains the prior allocation and all residents.
The native storage layer recomputes data and sparse flags from the new block;
it never treats the old allocation as live after transfer. The drop shim invokes
`drop_in_place::<T>` exactly at the live resident's aligned address. Padding need
not be initialized or exposed as a Rust reference. Drop/provider panic aborts
instead of unwinding through C. A drop shim cannot return a recoverable error.

Passing `--thread-neutral-provider` asserts that allocation and release may occur
on different Rust threads and every drop shim may run on any thread allowed by
its T. The example uses std::alloc, atomics and no captured allocator/TLS handle.
This assertion does not make a thread-affine provider safe. The generated control
owners retain PhantomData of every transitive host T, so Rust permits Send only
when those Ts are Send. Cell keeps controls !Sync. There is no blanket unsafe
Send, no Sync promise and no runtime type/Send tag.

The generated safe methods call separate hidden typed entries. Their typed
locals/references establish positive whole-object size, alignment, valid live
inputs, distinct writable output storage and appropriate lifetimes. Shared/shared
aliases are allowed. Incoming read-only `bytes` formals are synchronous `&[u8]`
arguments. They remain live on both worker exits and cannot be stored, consumed,
returned as a new view or retained after the call. The binding passes one `vv_bytes`
descriptor containing the original slice pointer and byte length; it neither copies
the payload nor calls across the boundary per byte. Empty and interior slices are
admitted. Mutable byte views and other slices remain outside this profile. A returned
resident loan is tied to its exact shared receiver; heap residence permits copying that
receiver's descriptor, while inline opaque fields remain rejected. No panic-capable
work occurs between ManuallyDrop detachment and outcome recovery. Worker bounds
and occupancy checks remain.

Some hidden entries qualify the mutable control pointer with C `restrict`.
The control is copied into a fresh local and the worker receives that local.
Only setup and writeback access the original control object. Other formals
are words or vacant opaque outputs. Every reachable worker uses frame values,
owned slot descriptors or their live backing allocations. An occupied slot
move copies the opaque representation and clears its occupancy flag without calling
the provider. The ordinary by-value and caller-owned `Slot` bindings supply
distinct receiver and output storage. Live backing must be disjoint from the
receiver's inline object, including when that receiver is a subobject of a
larger host allocation. An unsafe direct caller of a hidden entry must uphold
the same whole-call access rule. Raw entries continue to validate their
inputs independently, including allowed read-only aliases.

The renderer retains its by-value API and adds a `slots` module (appending `_`
until the name differs from every generated owner). `Slot<T>` owns either one
initialized T or no live value. `get` and `get_mut` borrow only a live value;
`take` makes its place empty, and Drop destroys only its live value. Slots inherit
their T's thread restrictions; native control owners remain !Sync.

Use `slots::on(&mut owner)` for receiver methods and
`slots::Access::<Owner>` for associated methods, with `&mut Slot<T>` for each
nonreceiver owning input or output. Every required live/vacant state is checked
before calling C. A mismatch returns `SlotCall::InvalidState` without transfer,
replacement or disposal. Ordinary `Success` and `Refused` commit the entire
declared live set before exposing scalar results: Err may consume an input.
These methods also abort on unexpected typed status0. Move receivers and returned
loans continue to use the by-value API; no slot companion is emitted for them.

Raw entries retain pointer preflight and return status0 before any transfer.
Every descriptor object passes whole-object range/alignment and exclusive-object
alias checks before its fields are read. Borrowed payload extents use the existing
byte-range arithmetic checks and must not overlap any nonshared argument object;
shared payloads may overlap. Zero-length payloads are not accessed and may be null.
These arithmetic checks do not establish memory readability or pointer provenance.
An unsafe caller must supply valid readable, initialized descriptors and payloads
for the full synchronous call, keep payload bytes unmodified, and keep borrowed
payloads disjoint from all storage that consumed or mutable owners may mutate or
release, including their resident allocations. Valid live-object and nominal-type
obligations also remain with that caller. Safe Rust slice lifetimes and exclusive
owner borrows establish the corresponding typed-call obligations.
Worker Err1 and Ok2 each publish their own checked live set. Raw no-transfer must
never be decoded as ordinary Err; typed wrappers abort on any unexpected status.
Link one provider/geometry/wrapper instance with its generated native units.
Private typed symbols do not validate arbitrary unsafe callers or establish a
stable public ABI. Safe mem::forget can leak a disposable wrapper; eventual Drop
and must-finish protocol actions are not guaranteed.
