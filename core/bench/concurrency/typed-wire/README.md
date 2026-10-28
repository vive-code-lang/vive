# Two layouts on one session

The client declares a word header followed by a cursor packet. `WireStep<Tag,Element,Tail>` and its high-level alias `SessionNext<Tag,Element,Tail>` name the exact next payload and remaining phases. The message wrapper carries a `buffer<Element>`. A send consumes the old endpoint only on success. Refusal returns the same endpoint and live payload, permitting a retry or an explicit abort. Both endpoint types hide the queue identity inside the module that owns the trusted descriptor declarations.

The native observer checks the same queue ID for both phases, the 8-byte and 16-byte allocations, and the exact backing address used on a full-queue retry and the subsequent receive. One path closes the receiver after the header and recovers the original Rust cursor on the sender. Another denies allocation of the second payload after the header has been delivered. Ordinary optimized Clang and fatal ASan/UBSan each ran nine roots with six queue refusals, six cursor closes, three closes on the receiving worker, six word reads, six EOFs and zero live cursors. The Rust library is the original optimized fixture; the sanitizer instruments the generated C, provider and observer.

The six source mutations cover the wrong send or receive layout, an advanced sender, premature finish, a thread-affine payload and a forged endpoint. Each exported root also requires the declaring module grants for both the channel and the cursor. The session wrappers need no new foreign authority.

The Lean state relates the sender and receiver phase lists to the single resident slot. It erases the ghost packet tag before taking the same capacity-one provider step. Successful receiving exposes exactly the receiver's current phase and admitted histories preserve that alignment. The model assumes the source method's payload premise at send and serialization of the capacity-one provider. The emitted C uses the existing untagged descriptor. [Queue and protocol proofs](../owned-channel/Queue.lean) · [Source program](client.vive)

The separate word-only client was compiled with this edition’s implementation at `b7285840`. Its typed and phase-erased Clang 18 `-O3` objects and stripped executables are byte-identical. Object text occupies 829 bytes and linked text occupies 1,792 bytes. At `-Oz`, typed object and executable text are each 26 bytes larger than their erased controls. The stripped file size is 14,632 bytes in all four builds. The comparison exercises the same word workload, provider, linker and resource checks. It measures code size, not throughput or the mixed-layout program’s size. [All size rows](word-footprint.tsv) · [Reproducer](../owned-channel/footprint.py)

From `core/`:

```sh
python3 bench/concurrency/typed-wire/check.py /tmp/vive-typed-wire --clang clang-18
lake env lean bench/concurrency/owned-channel/Queue.lean
```
