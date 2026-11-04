> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# R1: transported (shallow) footprint vs storage behind a handle (observed)

Expected answers: `EXPECTED.txt` (written first). Raw: `raw/run.log`. All runs MATCH.

| case | by value (copy of the 64 B holder) | by pointer to caller's holder | interchangeable? |
|---|---|---|---|
| callback does nothing | 1 10 1 10 | 1 10 1 10 | yes |
| callback mutates `holder.count` (copied bytes) | 1 10 1 10 | 1 10 **2** 10 | **no** |
| callback mutates `*holder.cell` (behind copied pointer) | 1 10 1 **11** | 1 10 1 **11** | yes |

clang 18.1.8 and gcc 14.2.1 at -O0 and -O2. Rust (1.87.0 and 1.98.0, opt-level 0 and 3): `deep [1, 10, 1, 11]`
(mutation through an `Rc<Cell>` field during `&Holder`) and `interior [1, 2]` (inline `Cell`). `reject_shallow.rs`:
`error[E0502]: cannot borrow `h.count` as mutable because it is also borrowed as immutable` on both toolchains.

## Interpretation
- Choosing copy or reference transport only requires that the **transported bytes** (the shallow representation) stay
  unchanged from call entry to every exit. Storage reached through a pointer field is shared by both transports, so
  its mutation changes neither convention's answer. Deep freezing is a separate, stronger fact. It matters for caching
  loads through handles across callbacks, not for selecting the convention.
- Rust is a precedent for exactly this footprint. `Freeze` is defined as containing no `UnsafeCell` "internally, but not
  through an indirection" (core docs 1.99.1, nightly-only API). The borrow checker refuses shallow mutation during a
  shared borrow, while inline `Cell` is an explicit exception. Under that exception rustc drops `noalias`, as E3 showed.
- This does not show which policy Vive should use when the shallow footprint might change: refuse, snapshot, or place
  semantics. It shows only which footprint the choice concerns.
