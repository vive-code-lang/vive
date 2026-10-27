# Experimental owning Rust entry

These ordinary Vive examples store one opaque Rust value type in the existing
Deque library and the independent Pair owner. No C container algorithm, handle
arena, per-value Box or Rust field-layout cast is involved. This integration draft
has not been compiled over its canonical source base.

`owners.vive` declares `opaque HostValue`. The source cannot pack, unpack, project,
hash or compare its representation. A trusted same-target Rust artifact supplies
the concrete nominal Rust type, nonzero size/alignment and monomorphized
non-unwinding drop shim. A host metadata line has six fields:

```text
HostValue CANONICAL_DECLARING_FILE RUST_TYPE SIZE ALIGNMENT DROP_SYMBOL
```

SIZE and ALIGNMENT come from that target-built provider object, not a hand-written
Doc layout or a build-host executable. The final Rust link must use the same
type/provider artifact. The initial profile requires Sized+Unpin+'static; it rejects
ZST/unsized or borrowed T, inline opaque record fields, resources, reachable Fault
and foreign leaves. Existing typed C and read-only Rust-host entries keep their
own admission rules.

`HostOwnMain.lean` consumes source, API config, host metadata and an output directory.
It emits the C units, native control geometry probe and manifest. The draft does
not yet register a public command or Lake target. A fresh private build of its
dependency closure and paired-spec integration are required before adoption.

The standalone Rust renderer supplied with the integration packet consumes the
explicit conditional-send-no-sync/private-typed manifest and the same-target C
geometry output. It checks host/control/word/loan geometry at compile time. Private
safe Rust methods call hidden typed entries; arbitrary raw callers retain the
guarded entry with no-transfer status0. Both heads use identical worker and
outcome writeback code. Typed entry omits only predicates already established by
the actual typed locals/references. Ordinary worker Err1 and Ok2 retain their
declared live sets; unexpected typed status aborts.

Queue::push returns the original T on growth refusal; pop initializes a T only on
success. front returns a resident loan tied to the shared queue borrow. Rust must
reject a later queue move or mutation while that loan is used. Descriptor copying
does not move the resident; opaque inline fields remain rejected.

Prepare Pair before detaching either Rust input. Pair::fill has the actual partial
Err outcome: Pair and the second input remain live. A successful first put may
already have transferred the first input; an occupied first cell consumes it as
the procedure declares. This is not an atomic try_new returning both original
inputs on every refusal. The independent fresh-table proof does not supply that
checker premise automatically.

Conditional Send needs the packet's explicit thread-neutral allocator/drop-provider
contract as well as PhantomData of every transitively owned Rust type. Cell keeps
controls !Sync; there is no blanket unsafe Send. A destructor/provider panic aborts
across the non-unwinding C boundary. Safe mem::forget may leak a disposable wrapper;
eventual destruction or must-finish protocols are not guaranteed.

The previous standalone qualification and actual Defra application adoption are
separate. Regenerate against the actual owning crate's Doc/provider artifact;
do not substitute the standalone provider's nominal Doc. This draft adds no
Surface connector, cross-target ABI guarantee or performance claim.
