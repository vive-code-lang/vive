# Checked buffer contraction

`buffer.shrink_to` keeps the initialized prefix and its element owners. An exclusive buffer is required. The ordinary runtime uses its allocator’s contraction operation. An owning Rust-host buffer requests the target layout before transferring the live descriptors and deallocating the old layout. Allocator refusal returns the original buffer.

The Rust host uses a 64-byte-aligned element provider and records backing pointers, payload identities, exact allocator layouts and drops on the success and refusal paths. The budget fixture observes the post-operation capacity on either exit. [Host client](host.rs) · [Provider](provider.rs) · [Budget client](budget.vive)

## Check the host layout and release trace

From `core/` with the [pinned Lean toolchain](../../README.md#try-it), Clang 18 with its ASan/UBSan runtimes, GNU binutils and Rust 1.88.0 via rustup, run

```sh
lake build vive nativeC nativeOwn
work=$(mktemp -d)
CC=clang-18 RUSTC="$(rustup which --toolchain 1.88.0 rustc)" \
  python3 bench/buffer-shrink/check.py --out "$work/host"
lake env lean bench/buffer-shrink/Shrink.lean
```

The [native runner](check.py) reads the element size and alignment from the Rust provider's object file, generates C using that layout and links it into a Rust caller. On success it reports 98 aligned host histories, including 21 refused contractions, followed by 180 allocation-budget outcomes and one rejected resident loan.

The Lean command checks the [reference theorems](Shrink.lean) for an arbitrary live array and allocator state. They establish that a request for the current capacity preserves the buffer, refusal returns the original buffer, successful contraction keeps the live elements and shrinking empty storage to zero needs no allocation attempt. To check growth in the other direction, use the [relocation fixture](../storage-growth/README.md).
