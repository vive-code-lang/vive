> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# R4: ownership use and type-level acceptance (observed, with one recorded miss)

Expected answers: `EXPECTED.txt` (original prediction plus a dated addendum before run 2). Raw: `raw/run.log`, `raw/run2.log`.
- `closure_ok.rs`: prints `borrowing closure is Fn: 6` (1.87.0 and 1.98.0, opt-level 0 and 3).
- Run 1 `reject_fnonce.rs` (closure written directly as the argument): **predicted E0525, observed**
  `error[E0507]: cannot move out of `s`, a captured variable in an `Fn` closure` on both toolchains. **Miss.**
- Run 2 `reject_fnonce_let.rs` (closure bound to a local first): `error[E0525]: expected a closure that implements the
  `Fn` trait, but this closure only implements `FnOnce`` on both toolchains, as predicted in the addendum.

## Interpretation
- In both forms the data types (`String`, `usize`) are unaffected. What changes is a callable capability that depends
  on the ownership mode of a use inside the body. The rejection moves with the inference direction. When written as
  the argument, the expected bound fixes the kind and the body fails. When let-bound, the body fixes the kind and the
  call fails. So "type inference is independent of modes" holds only for a separated data-type judgment. Higher-order
  acceptance couples them, and expected types flow backward. This agrees with Astra's round-1 point.
