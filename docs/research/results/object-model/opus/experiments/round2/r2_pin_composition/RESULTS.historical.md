> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# R2: address sensitivity composes through inline storage, not through handles (observed)

Expected answers: `EXPECTED.txt` (written first). Raw: `raw/run.log`. All runs match.
- `unpin_ok.rs` compiles and prints `handle types are Unpin; pointee unchanged after moving the record=true; value=7`
  on rustc 1.87.0 and 1.98.0 at opt-level 0 and 3. Asserted `Unpin`: `Box<Stable>`, `Pin<Box<Stable>>`, `&Stable` and
  `ByHandle { inner: Pin<Box<Stable>> }`, where `Stable` contains `PhantomPinned`. The record moved through a
  non-inlined function; the pointee address was unchanged.
- `reject_inline_pinned.rs` (`Inline { inner: Stable }`): `error[E0277]: `PhantomPinned` cannot be unpinned` on both.

## Interpretation
- Rust's rule (std 1.99.1 `Unpin` docs): auto-implemented "so long as all of the types that compose its fields are also
  `Unpin`", and `impl<T, A> Unpin for Box<T, A>`. Also: "`Unpin` has no consequence at all for non-pinned data."
  Address sensitivity therefore attaches to storage over a pinned interval. It propagates to containers that hold that
  storage inline. Handles and references that only designate it stay movable.
- This complements Astra's round-1 control (moving `!Unpin` before pinning; `Pin<Box>` transported as one pointer). It
  is a precedent for a composition rule, not a claim that Vive must copy Rust's `Pin` API.
