# Re-export a reader or bind an index

The alias uses the original parameter order. The function supplies a fixed index and takes just the span. See [the client](forward.vive).

```vive
pub import "../reader.vive" as r (Read, read as at_index)

pub fn at_one(xs:span):Read => r.read(xs, 1)?
```

Run `python3 -m unittest surface.tests.component.test_word_span_forwarding` from the repository root. It replays the [recorded cases](CASES.json) through the current compiler. See [word spans](../README.md) for the host call.

## Original qualification

The following results and restrictions apply to the revisions named in the study.

The selected API equals the explicit `at_one(view words:Words)->lib.Read`
wrapper. Target order and canonical types stay intact, including scalar inputs
before the Words root. Numeric/Bool bindings retain their exact contracts; the
root remains unbound. Seven independent APIs compare aliases with explicit,
provider-free and nominal scalar controls. Nominal domains named Words stay scalar.

Exactly two normal modules participate through one client import edge. The target
must be public and ordinarily defined. Current original/Linked facts revalidate
the target, readonly mode, parameter order, canonical contracts and generated
arguments; a synthesized body alone grants no authority. The original qualification excluded windows anywhere in the
graph, as well as chains, prototypes, operations, mixed profiles and extra edges.
The later [window-library alias gate](../window-forwarding/README.md) separately
adopts exact historical window refusals; old packets and receipts remain unchanged.
Scalar/Bytes paths retain their contracts.

| Final comparison | Reference | Native O0/O3 |
| --- | ---: | ---: |
| Alias/explicit × requested inline/shared | 24 | 48 |

These are six projected tapes from three existing helper rows. Original backing,
origins and results stay unchanged; only independently declared bound/public
inputs differ. They are neither new numerical holdouts nor a new Core baseline.
Actual checked Core and exact C headers cover root ordering. The test observer
inserts the span at its independently specified public input position.

Nine Source methods pass normal/-O: the original eight retain 75 recorded
diagnostics per mode, plus one separately frozen scalar compatibility pair;
twenty-six original authority controls remain separate from one post-model
coherent-empty-map control. Seventy-two adjacent methods and 81 units pass normally.
The [first-failure record](DIAGNOSTICS.md) preserves two repaired authority gaps,
one corrected shared-Node test mutation, the zero-command guard stop and the
interrupted pre-repair prefix. The final run holds `1f10885b5` plus its captured
four-file compiler change, including the new module; no clean-commit claim.
All 48 final executables were retired: 757,024 logical bytes. No Rust outputs;
shared active Lean caches remain. Paired draft143 / contract154 passes generation and static checks. The separate scalar
compatibility control matches isolated pre-feature admission and its manual API.

Core lowering, word/span ABI and reviewed lock are unchanged. Ordinary alias
selection adds no general lifetime/Fault/native theorem, deployment-size,
performance or whole-agent efficiency result. [Normal tools](tools/README.md) pass five histories/23CLI calls on the first run,
including static-editor refusal and checked explicit editing. Nineteen host-build
requests exit0 with unchanged declaration binary; no program/post-edit runtime.
[Retained evidence](EVIDENCE.md) restores 1,927 exact members and checks saved
results without rerunning target programs; earlier attempts remain separate.
