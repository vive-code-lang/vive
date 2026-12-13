# Correction: stored owning payload guard timing

This additive correction supersedes specific causal descriptions in the retained
S-MODULE-015/016/020 packets and results. It changes no input, independent oracle,
publication, actor effect, recorded exit/count, compiler behavior, Core ABI or
qualification pin. No new target or emitted-Core execution was performed for this
source review, inspected at `ab122f2fd84175cd4cd53960b325d8ac6f2735c8`.

## Correct causal account

A provider-mapped stored owning sum is an opaque physical carrier. Merely storing,
passing or returning that envelope does **not** inspect and refine its selected
scalar payload. With nontrapping scalar gates, the exact formal-return relay
(including the client-local private relay) can return a WriteState carrying Code64.
The subsequent `finish`/`settle` match destructures the envelope; its scalar binding
checks Code's domain before the selected arm body. That guard refuses Code64.
A preceding scalar argument/body guard may refuse earlier. These are separate
checks; neither should be moved or credited to provider-result materialization.

The source path is explicit:

- [Ownership/Lower.lean](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Lower.lean): `sourceCall`
  returns the successful stored output place without a payload match; `bindField`
  tracks physical owning carriers and uses `guardPayload` only for noncarrier
  fields. `openMatch` consumes the envelope; `matchOwner` binds each selected
  payload through `bindField`. In the writer's NoReceipt arm, the Uncertain owner
  is tracked before the Code field is guarded.
- [Provider/Emit.lean](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Provider/Emit.lean): `emitCall` likewise
  returns an ownerTypes-mapped stored result directly. Its copyable stored-result
  decoding path is different and must not be generalized to owning carriers.
- [Lowering/Numeric.lean](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Lowering/Numeric.lean):
  `guardScalar` checks the selected Code domain using the current refusal route.
  Existing selected-owner cleanup therefore protects refusal at that match.

For S015/S016 the candidate stores in the caller but then passes the opaque
carrier into its consumer; the control flushes/stores inside that consumer. Both
can reach their selected match before Code64 refusal. For S020, both public relay
and isolated local relay can run before unchanged `finish` performs this check.
Exact actor outputs, selected release and held0 corroborate finite behavior, but
cannot distinguish these locations or prove helper entry/intermediate custody.
There is no independent entry marker in these cohorts.

## Historical statements superseded, bytes preserved

The following are provenance records, not new expected values. Their original
fields and frozen bytes remain unchanged so old receipts remain reproducible.
Read their causal prose together with this correction:

| Historical artifact | Superseded field or passage |
| --- | --- |
| [S015 CONTRACT](../../surface/tests/modules/incoming-owning-sums/CONTRACT.md) | Thirteenth-context paragraph asserting selected Code validation before `settle` and caller provider-result cleanup |
| [S015 EXPECTATIONS](../../surface/tests/modules/incoming-owning-sums/EXPECTATIONS.json) | Code64 row `causality` |
| [S015 retained result](results/incoming-owning-sums-linux-20261117.json) | `causal_limits[0]` |
| [S016 CONTRACT](../../surface/tests/modules/public-owning-consumers/CONTRACT.md) | Code64-before-policy-entry paragraph |
| [S016 retained result](results/public-owning-consumers-linux-20261117.json) | `causal_limits[0]` |
| [S020 CASES](../../surface/tests/modules/public-envelope-returns/CASES.json) | `limits` Code64 passage, `local_runtime_subset.limits`, Code64 row `failure_location` (the label `provider-result-before-stage` is historical, not an observed location) |
| [S020 CONTRACT](../../surface/tests/modules/public-envelope-returns/CONTRACT.md) | Main/local Code64-before-relay descriptions |
| [S020 retained result](results/public-envelope-returns-linux-20261117.json) | `timing_limits` final sentence |

The three original receivers' `plan.limits` / copied `report.limits` strings also
repeat these descriptions: [S015 check.py](../../surface/tests/modules/incoming-owning-sums/check.py),
[S016 check.py](../../surface/tests/modules/public-owning-consumers/check.py) and
[S020 check.py](../../surface/tests/modules/public-envelope-returns/check.py).
Those strings and retained run receipts are not a measured guard-location probe.
This note corrects their interpretation without relabeling or rerunning them.
All publications/effects remain valid expectations; none was derived from this
source inspection. The prospective
[nested-argument design](../../surface/design/owning-call-arguments.md) must track
a physically successful opaque result before later arguments, preserving the
existing explicit-binding control's refinement boundary rather than inventing
an eager guard. Native ABI and public/private/provider authority are unchanged.
