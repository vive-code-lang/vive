# Pure Result computation in numeric templates

Numeric templates can compute with closed scalar-payload Results internally,
including a known-context scalar match value. Ordinary helper results may carry
those Results; helper parameters and the template's numeric signature remain
scalar. This reuses checked specialization and scalar joins, with no generic
native ABI. Read the [proposal](RECOMMENDATION.md) and
[S-INFER-003](../../../spec/SPEC.md#s-infer-003).

## Gates and pins

| Gate | Source / compiled tools | Actual result |
| --- | --- | --- |
| Pre-change baseline | `4fb0b92e725e6c7cbe52a76d1f5b437564ab5e80` / `e3bd3309bedf9c873f058b7102e70523c24e278d` | Eleven expected statuses: ten exit 0, candidate exit 2/S_UNSUPPORTED |
| All-five build | `e0d146031649498b3466bc6f8e04d51ea9418a5f` / same | Exit 0; 48.872473 s |
| Focused components | Same source/tools | Exit 0; 56 methods, 4.158 s unittest / 4.328867 s supervisor |
| Runtime | `5b8a7974d35343fe5e03d0d942cd4ceaf69af24b` / `e0d146031649498b3466bc6f8e04d51ea9418a5f` | Exit 0; all 108 commands exit 0, 28 Reference / 56 native observations |
| Full regression | Same source/tools as runtime | Test/supervisor exit 0; 2,946 methods, zero failures/errors/skips; 368.463 s unittest / 371.337999 s supervisor |

The five-file packet is frozen at `4fb0b92e725e6c7cbe52a76d1f5b437564ab5e80`,
and seven additional valid-control fence pairs at
`2ee33891773121a55b1042b671c3d8ada02948b6`, before new target observations.
The complete source and helper-factored concrete control remain visible.
`Value` and `Twin` both exclude zero and have identical bounds, while remaining
distinct nominal specializations. Four literal histories select values across
both instances. Three other histories exercise existing input-domain guards;
they are not template-body arithmetic traps.

Runtime covers both entries, candidate/control, inline/shared calls and native
O0/O2: eight cells and sixteen ELFs. It checks the actual three-input/one-output
prototype, complete output words, refusal sentinel `987654321` and two adjacent
canaries. The host is an explicit arity/symbol adaptation of the qualified
scalar observer, not a new independent oracle. All sixteen owned executables
were removed and their absence verified: 251,648 logical / 262,144 allocated
bytes recovered. The full run's isolated Cargo target was never created.

## Checks that remain strict

Every match arm contributes its calls, expression nodes and payload bindings
to the existing template budgets. The independent boundary actor admits
16 × 1,024 cloned nodes and rejects 16,416. Arm-local payload names cannot cross
into siblings. Demanded instances still check exact nominals, constants,
exhaustiveness and payload arity. Unused public definitions retain lexical and
call-closure preflight with dependent typing explicitly deferred; they cannot
hide an unknown name, recursion or external provider in an unselected arm.

Named sums, records, nested or owning Result payloads, outcome helper parameters,
resources/owners, host/view/task authority and effectful or external computation
remain excluded. Existing private/public generic tests and scalar-match fixtures
remain intact. No resource-duty join, universal generic proof, native theorem,
compile-time/runtime/binary-size or whole-agent efficiency result follows.

The full run saves a start, outcome and stop event for every method. Its
2,946-method success is a new observation. The original incomplete full under
[#459](https://github.com/vive-code-lang/vive/issues/459) remains preserved with
unknown normal completion status; this run does not establish its failure's
cause. The formerly implicated IO case passed here without changing its timeout.

The [combined evidence summary](../../../../docs/research/results/numeric-template-matches-linux-20261118.json)
records immutable upload, fresh download, all-member identity checks, standard
isolated restore and optimized saved-reader verification, each exit 0. Nine
members retain 495,905 payload bytes, 282 raw captures, 50 exact Git objects and
notices. Prefix normalization is disclosed; original receipts remain unchanged.
Restore with `python3 scripts/artifacts.py restore numeric-template-matches-linux-20261118 --from release`.
