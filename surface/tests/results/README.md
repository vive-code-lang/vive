# Returned scalar results

This corpus is frozen before the Surface implementation. `returned.vive` specifies eleven small functions; the independent Python oracle imports no compiler and does not read generated code. Its 131 inputs distinguish ordinary `Ok`/`Err` values from traps, both payload domains, boolean payloads, invalid caller inputs, early loop returns, helper traps, and zero-argument entries.

The proposed bounded slice admits `Result[Scalar, Scalar]` return contracts and direct `return Ok(value)` / `return Err(value)`. Both arms are normal returns. The callable experiment transports a tag (`0` for `Ok`, `1` for `Err`) and one word payload through existing Core named outputs. A trap publishes neither output. Existing single-scalar exports retain their ABI.

This does not yet implement general sums, result-valued parameters/locals/calls, matching, propagation, nested/resource payloads or automatic cleanup. It does not choose a production representation. The existing hand-authored [Core control](../outcomes/README.md) is prerequisite evidence; it is not evidence that this Surface corpus already compiles.
