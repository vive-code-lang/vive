# Checked buffer contraction

`buffer.shrink_to` keeps the initialized prefix and its element owners. An exclusive buffer is required. The ordinary runtime uses its allocator’s contraction operation. An owning Rust-host buffer requests the target layout before transferring the live descriptors and deallocating the old layout. Allocator refusal returns the original buffer.

The Rust host uses a 64-byte-aligned element provider and records backing pointers, payload identities, exact allocator layouts and drops on the success and refusal paths. The budget fixture observes the post-operation capacity on either exit. [Host client](host.rs) · [Provider](provider.rs) · [Budget client](budget.vive)

With Clang 18, Rust 1.88 and the Core `vive`, `nativeC` and `nativeOwn` executables built, run `python3 bench/buffer-shrink/check.py --out /tmp/vive-buffer-shrink` from `core`. The host checks 98 aligned layouts and allocation histories, including 21 refused contractions. The Reference fixture covers 180 budget and refusal combinations. A separate checker fixture holds a resident loan across the contraction attempt. [Executable checks](check.py)

The Lean theorems evaluate the actual Reference operation on a buffer register with an arbitrary live array and allocator state. They establish the unchanged target, the unchanged original on refusal, the preserved live array on success, and the zero-attempt release of empty storage. Run `lake env lean bench/buffer-shrink/Shrink.lean` from `core`. [Reference theorems](Shrink.lean)
