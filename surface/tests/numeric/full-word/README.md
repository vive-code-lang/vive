# Full-word checked domains and exact tool JSON

The [program](candidate.vive) uses `domain Word = word` and
`arithmetic trap`. Its results range from zero through
18446744073709551615. Every intermediate must fit its own domain.

Run these examples from the repository root.

```sh
numeric=surface/tests/numeric
./vive run "$numeric/full-word/candidate.vive" --entry add --inputs '["18446744073709551614",1]'
./vive run "$numeric/conversion-operands/source.vive" --entry run --inputs '[2,0]'
./vive run "$numeric/conversion-operands/source.vive" --entry run --inputs '[2,2]'
```

The first result is the decimal string `"18446744073709551615"`.
In the [conversion example](../conversion-operands/source.vive),
`17 + Byte(i)` computes 19 in `Byte`. The last call computes
`Byte(17 + i)`. It exits 1 with `{"status":"trap"}` because the sum
exceeds the upper bound of `Count` before the conversion.

## Replay the cases

```sh
python3 -m unittest surface.tests.component.test_full_word_domains
```

The [test](../../component/test_full_word_domains.py) compares Reference
and both native C interfaces with the [word](CASES.json) and
[narrow](NARROW.json) cases. It also runs the
[bitwise](../bitwise/README.md), [shift](../shifts/README.md),
[division](../division/README.md), [literal](../contextual-literals/README.md)
and conversion cases. The [signed cases](../signed/README.md) include
records and variants. [Private generic functions](../../inference/private-numeric-generics/README.md)
share arithmetic across different domains.

The [count example](count-limit.vive) accepts the entire word interval.
It returns on the first iteration, even for `word.max`.

## Replay borrowed host reads

The [capture](captured.vive), [bitwise operations](../bitwise/host.vive),
[division](../division/host.vive) and [shifts](../shifts/host.vive)
take a borrowed store. With Lean, a C compiler and Rust installed, run
the [host test](../hosts.py) from the repository root.

```sh
python3 -m unittest surface.tests.numeric.hosts
```

These programs use ordinary checked arithmetic. The historical host
observer recorded a refusal with no fault when a capture, conversion
or arithmetic operation failed. The test checks the Reference outcome
and the exact sequence of [Rust field callbacks](../trace.rs). A failing
left operand skips reads on the right. An eager bitwise operation still
reads the right operand even if the left operand fixes the final bits.

The [earlier programs and receivers](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/numeric)
belong to their original compiler and calling conventions.

## Earlier qualification

S-NUMERIC-001 admits ordinary named nonnegative domains through
18446744073709551615. Arithmetic stays mathematical and checked: carry, high
product, underflow and declared-domain failures trap before publishing a result.
Proven narrow operands keep their old lowering. This adds no built-in width type,
numeric default or modular Source arithmetic.

```vive
pub domain Tick = 0..18446744073709551615;
pub next(n:Tick)->Tick { return n + 1; }
```

S-TOOL-001 encodes integer data outside the interoperable JSON interval as canonical
decimal strings, before API hashing and in Surface tool replies. CLI large inputs
require those strings; small numeric strings and unsafe bare numbers refuse
S_INPUT/exit2. Semantic Emitter inputs remain exact Python integers. Existing
small APIs, raw Core observation executables and C/Rust ABI keep their contracts.
Count, operation-adapter and storage/capacity limits remain separate and unchanged.

## Independent inputs and actual execution

[Contract](CONTRACT.md) `644ae151a`, [Sources](candidate.vive) `482d812ae`,
[manual cases](CASES.json) `1428cc0a3`, [six informed narrow rows](NARROW.json)
`fe21599ac` and [diagnostic decisions](DIAGNOSTICS.md) precede shared integration.
The eight-method component harness is frozen at `629ce47bf`; the public tool
replay at `e940e33f3`. The 34 arithmetic, six narrow and four capture histories
remain distinct. None is generated from compiler outputs.

| Runtime corpus | Reference | Public C native | Rust safe / raw |
| --- | ---: | ---: | ---: |
| 34 arithmetic rows, Core + both Source strategies | 102 | 408 | — |
| Six informed narrow rows, baseline only | 12 | 48 | — |
| Four capture rows, Core + both Source strategies | 12 | — | 24 / 24 |

Both O0/O3 and native integer-product/confirmed portable limb-product profiles
pass. Saved preprocessing proves the selected path; generated product code uses
the exercised helper. Pure C exports preserve the actual caller result-pointer
sentinel on trap. Captured Rust inputs use the separate by-value f2 carrier;
its false raw word is inactive, not a Source error payload. Host callback traces
observe retained inputs, not handle clears or physical loads.

All six narrow generated Core files and selected API byte streams match the
pre-code baseline exactly. That comparison is not a new narrow runtime run.
The arithmetic runtime needed no Source, production or expected-value repair.

## Public tools and compatibility checks

The [actual public replay](tool_roundtrip.py) passes in normal/optimized Python:
38 CLI input actors, 56 real Node JSON.parse/BigInt/fingerprint checks, two
physical editor changes with API/context reads, and source-map JSON checks.
Four success inputs per Python mode execute through CLI run's Reference route.
One separately built observation executable preserves the raw Core maximum-word
protocol; no JavaScript-safe claim is made for that raw stream. No editor or
source-map fields were invented.

Focused Source checks pass 45 normal methods and 31 optimized methods. Fourteen
operation-body evidence tests intentionally refuse Python-O; they pass normally
and are excluded from the optimized count. Host regressions pass76, Bytes/count30,
record98 and unit77 methods normally. Existing numeric-budget forecast changes
are explicit; old literal/position fixtures stay byte-identical.

The first Source run exposed harness assumptions: compile_source returns the
whole API, Checked defaults to the internal profile, and the isolated positive
module needed a function. Corrections retain the selected API literal, math/wire
oracles and original failure logs. The first baseline C export request lacked
its required vive_ prefix and stopped at zero builds. Only observer/export names
changed in the fresh successful run. No production repair was needed.

## Replay, retention and limits

[Runtime](runtime.py), [observer](observer.rs.in), [saved inspection](review_saved.py)
and the public tool replay keep their scopes separate. Original/corrected
producers, first failures, working files including json_wire.py, emitted Core/
C/Rust, preprocessing proofs, tapes and reports are in the
[verified release packet](EVIDENCE-20261112.md). Post-run portable helper edits add no fresh execution claim.
Saved reports pass normal/optimized inspection; carry, high-product status and
portable-proof corruptions refuse in both modes.

All 164 recorded runtime outputs retired22,992,824 summed logical bytes; the
separate published CLI build artifact retired17,760 bytes. Allocated blocks were
not measured. No Cargo cache/new Core build; shared roughly2GiB Lean cache remains
for active consumers. Core source/review lock is unchanged.

Division/remainder, signed/exact integers, new count/capacity admission, broader
resources, native refinement, performance/deployment and whole-agent minimum2×
remain separate gates. These finite cases do not make the language complete.
