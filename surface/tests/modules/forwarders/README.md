# Forward arguments by name

In the [current client](bindings.vive), `c.mix(.., delta:0)?` passes
the caller's `left` and `right` to the same names in
[mix](contracts.vive). Write explicit arguments in the target's
declaration order. The [positional client](explicit.vive) makes the
same calls without `..`. The [asymmetric client](asymmetric.vive)
weights each position differently so that swapping two inputs changes
the result.

Run the [component test](../../component/test_forwarders.py) with a
built compiler.

```sh
python3 -m unittest surface.tests.component.test_forwarders
```

Both clients run the [original](cases.json) and
[asymmetric](asymmetric.json) histories. The public wrappers declare
their own input and result types. If a parameter changes name at the
target, update the call. Inputs outside a declared domain produce
`S_INPUT` before the call. A result outside the domain takes the
refusal exit.

## Historical forwarding declarations

The following qualification covers the earlier declaration syntax and
tools at the cited revisions.

These declarations are **qualified through Core, Reference and native outputs**
at `0454add4`. The literal behavior and refusals were frozen before compiler work
at `c3152cf0`, with the missing-member diagnostic corrected at `61b4fed4`.
`explicit.vive` is the existing-language
control; `bindings.vive` and `bridge.vive` use the candidate form. The separate
192-case policy corpus remains unchanged.

Named binding must preserve target formal order, including reversed binding
notation, a bound middle parameter and zero remaining parameters. Bool constants
remain distinct from integer constants. A permanently refused result still
guards an unused public input. Imported forwarding chains retain the original
nominal domains and closed API. No alias/body editor may invent an editable block.

The expected public contracts in `cases.json` are authored independently of the
new compiler. Compare them and the explicit wrapper's API with the proposed
declarations. A dependency body edit changes graph freshness without changing
that API; a public formal change changes or rejects the derived contract.
Context must expose the actual declaration and retain the target body when
dependency behavior is requested. Source maps identify both origins accurately.

Require both lowering strategies, real Core admission, Reference/native
O0/O2/ASan+UBSan under Clang and GCC, all literal rows, located source refusals and
an admitted mutation that changes a bound literal. Candidate resource/provider
graphs remain unsupported. Existing resource modules and ordinary explicit
signatures retain their separate qualified behavior.

`surface/tests/component/test_forwarders.py` checks the authored APIs, located refusals,
source maps, dependency changes, declaration context and editor refusal. The
linker caps synthesized formal/argument positions at 8,192 across the complete
graph before building forwarding bodies, including unused declarations.
Only direct imported public targets are supported; target parameter order and
contracts determine the resulting signature. Named bindings accept integer and
Bool literals, checked against the selected nominal domain. No closure, dynamic
capture or new Core operation is generated. The paired reference is
[S-MODULE-004](../../../spec/SPEC.md#s-module-004); this development profile is
not a production syntax freeze.

Run `replay.py --lake PATH --cc clang --core-tools-built-from REVISION
--artifacts NEW_DIRECTORY --report PRIVATE_JSON`, then repeat with GCC. It
materializes the exact frozen `.txt` sketches as source in the artifact directory,
including the original shared policy. Per compiler, the required totals are
944 Reference and 2,832 native observations: the two 192-case policy spellings
and both 33-case declaration/explicit-control sources, each under both call
strategies, plus both forms of eleven later asymmetric peer holdouts.
Native profiles are O0, O2 and ASan+UBSan. Fourteen located source
refusals and six admitted wrong-literal/argument-position controls are recorded separately.
Both source snapshots must identify the same clean commit. Raw process logs,
generated Core/maps/C and executables stay in the private artifact directory.

At `0454add4`, both compilers pass every required row, refusal and mutation.
All 176 sanitizer batch stderr logs are empty. The
[retained report](../../../../docs/spec/results/surface-static-forwarding.json)
contains actual observations and normalized command records; `evidence.py`
validates them against both independent corpora. Corruption tests reject missing
lanes, changed values/guards/APIs, incorrect origins and missing controls.
The raw-log audit remains producer-reported to reviewers without those local
artifacts. No timing, deployment-size, whole-agent or universal proof claim follows.

Peer review identified that addition in the original `mix` cannot expose a
same-domain argument swap. `asymmetric.json` and its separate sources were frozen
at `39b56f0e` after implementation but before replay. The positional weights
4/2/1 distinguish bound and unbound argument swaps without changing the earlier
oracle or measured source workload. The first replay at `53a0a3da` stopped on a
harness transport error: zero-argument Reference cases require `-`. Those failed
reports remain local; their partial observations are not qualification evidence.
The merged-source replay at `aee1cbbf` completed every positive Reference/native
row but stopped because the harness expected refusal status 1/stdout; the actual
CLI contract is status 2/JSON stderr. Correcting that transport does not relax
any frozen diagnostic. Refusals now run first so transport errors fail promptly.
