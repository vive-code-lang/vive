# Scalar match values

The [current example](../../spec/examples/scalar-match-value.vive) exercises
a positive domain and a boolean join. The [effect source](effects/selected.vive)
compares an inline match with a call to a helper that returns from each arm.
Run both from the repository root after building the compiler.

```sh
python3 -m unittest surface.tests.component.test_scalar_match_value
```

The test compares the original six scalar rows and two boolean outcomes
in Reference and C, with a short arm and a block that uses `yield`.
Both effect entries use the original four rows. C checks the exact call
order and the untouched output on refusal. Reference checks the selected
result using a local replacement for the foreign stamp operation.

## Earlier qualification

The observations below and [draft sources](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/scalar-match-value)
describe an earlier grammar and API. Their fences on records, stored
results, transfers and task contexts no longer describe scalar match
admission. See the [current rule](../../spec/SPEC.md#s-outcome-016).

A known numeric-domain or Bool context can receive an exhaustive match value.
The selected arm writes a fresh vacant Core word, then common computation
continues. No zero or default value is invented for `Positive = 2..9`.
See [the design](../../design/scalar-match-values.md) and
[S-OUTCOME-016](../../spec/SPEC.md#s-outcome-016).

## Reproducible boundaries

| Gate | Source / compiled tools | Observed result |
| --- | --- | --- |
| Pre-change baseline | `27415b301513caab042c19990fe60a8637e95ee9` / `b87ba9fbe3809599b1ff6271ace79a821444c564` | Seven expected statuses; candidate syntax refused, factored helper control admitted |
| All-five compiler build | `e3bd3309bedf9c873f058b7102e70523c24e278d` / same | Exit 0; 200.250588 s |
| Focused components | `e3bd3309bedf9c873f058b7102e70523c24e278d` / same | Exit 0; 72 methods, 2.075 s unittest / 2.275595 s supervisor |
| Numeric runtime | `569221f644f5a4014ea4aaf1e93ab43bb84005d2` / `e3bd3309bedf9c873f058b7102e70523c24e278d` | Exit 0; 76 commands all 0, 24 Reference / 48 native observations |
| Observable effects | `c6dbc3a2d582f14a903c24fe45b572a271102c80` / same compiled tools | Exit 0; 71 expected statuses: 70 exit 0 and one exact missing-grant exit 1; 16 Reference / 32 native observations |

The original five-file numeric packet is frozen at
`27415b301513caab042c19990fe60a8637e95ee9`; additional profile-control pairs
precede target execution at `bc2d35bbe7d8cb2a135ce2148be63f3a8b3ea144`.
The separate five-file [effect packet](effects/FEASIBILITY.md) is frozen at
`fba3a67140b89575d29f65f1210319a1039db66c`. Neither packet's expectations
were derived from observed compiler outputs.

Both runtime gates compare candidate and ordinary helper control, inline and
shared calls, and native O0/O2. The numeric gate has six distinct histories:
four successful publications and two selected arithmetic traps. It checks full
output words, refusal sentinel `987654321` and two adjacent canaries. Bool has
Source/API coverage only. The effect actor reuses the unchanged scalar stamp
provider: marker 10 records the scrutinee, 20/30 the selected arm and 40 the
continuation. Its four native histories distinguish success from a selected
conversion trap; trap traces omit 40 and preserve sentinel `18446744073709551614`.
Reference observations cover publication, not the real native marker trace.
Explicit native provider trust is required; before/after provider snapshots agree.

Each runtime gate retired eight owned ELFs and checked their absence: numeric
125,728 logical / 131,072 allocated bytes; effects 127,680 / 131,072 bytes.
No shared Cargo output was created or cleaned. The active Lean build cache is
retained for continuing compiler work.

## Static checks and compatibility

Focused tests cover exact same-bound nominal mismatches, exhaustive tags and
payload arity, invalid constants in unselected arms, payload scope escape,
authored match/arrow sites, checked emitted Core in both call modes, and valid
controls before broader profile refusals. Literal arms cannot choose an unknown
nominal result context. Existing match, returned-match, module, pattern, record,
iteration, spawn and numeric-template syntax cases remain checked.

The previous returned-match packet remains byte-identical. Its
[additive adoption](../returned-match/ADOPTION.json) names exactly two changes:
a known-context parenthesized match now admits, while an unfinished typed
binding now reaches `S_RETURN`. The other ten historical diagnostic expectations
remain active. Completing the binding also admits through both checked Core modes.

Resources, owned products/private carriers, host schemas or host/view/text
signatures, task/spawn contexts, numeric templates, physical/logical frames,
record/outcome result joins and nonscalar payloads remain outside this profile.
No new Core instruction, ABI, grant or theorem is introduced. Finite trace tests
do not prove universal effect ordering, general native refinement or custody
neutrality. There is no new compile-time, binary-size, token-efficiency or
whole-agent gain claim. The broad incomplete regression
[#459](https://github.com/vive-code-lang/vive/issues/459) remains open.

Raw receipts and exact selected Git inputs are retained in the verified
[combined evidence summary](../../../docs/research/results/scalar-match-value-linux-20261118.json).
The immutable private release contains nine members (384,864 payload bytes),
217 raw captures and 108 exact source objects. Upload, fresh download, all-member
identity checks, standard isolated restore and the optimized saved-byte reader
all exit 0. The earlier IEEE transport integration smoke remains a separate
historical observation in that asset. The first spec metadata parity failure
and its correction are recorded as tool observations, distinct from raw process
logs. Restore with `python3 scripts/artifacts.py restore scalar-match-value-linux-20261118 --from release`.
