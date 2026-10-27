# Forwarding declaration holdouts

These declarations are **implemented for Surface checking; native qualification
is pending**. The literal behavior and refusals were frozen before compiler work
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

`surface/tests/test_forwarders.py` checks the authored APIs, located refusals,
source maps, dependency changes, declaration context and editor refusal. The
linker caps synthesized formal/argument positions at 8,192 across the complete
graph before building forwarding bodies, including unused declarations.
Only direct imported public targets are supported; target parameter order and
contracts determine the resulting signature. Named bindings accept integer and
Bool literals, checked against the selected nominal domain. No closure, dynamic
capture or new Core operation is generated. Paired reference promotion follows
the pending full-flow qualification; this experiment is not a syntax freeze.

Run `replay.py --lake PATH --cc clang --core-tools-built-from REVISION
--artifacts NEW_DIRECTORY --report PRIVATE_JSON`, then repeat with GCC. It
materializes the exact frozen `.txt` sketches as source in the artifact directory,
including the original shared policy. Per compiler, the required totals are
900 Reference and 2,700 native observations: the two 192-case policy spellings
and both 33-case declaration/explicit-control sources, each under both call
strategies. Native profiles are O0, O2 and ASan+UBSan. Fourteen located source
refusals and two admitted wrong-literal controls are recorded separately.
Both source snapshots must identify the same clean commit. Raw process logs,
generated Core/maps/C and executables stay in the private artifact directory.
