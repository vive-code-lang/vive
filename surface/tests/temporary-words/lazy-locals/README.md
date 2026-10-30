# Lazy scalar scratch: measured, not selected

The opt-in implementation at `8ff9869e` removes eager initialization and final
drops for ordinary scalar locals in typed exports. Public result formals keep
their transport rules; shared helper outputs become live immediately before the
call, after argument snapshots. The normal emitter remains unchanged.

The fifteen helper cases were frozen at `436628b4` before implementation. Six
Result-alias cases at `2a430402` are explicitly later holdouts. Together with the
existing corpora, qualification covers 308 scalar Reference/924 native,
532 resource Reference/1,596 native, and 100 retained-owner Reference/300 native
observations. Both strategies and O0/O2/fatal ASan/UBSan run against literal
expectations. The initial normal-emitter helper baseline adds 30/90 observations.
Actual source/tool revisions remain in the
[receipts](../../../../docs/research/results/lazy-scalar-locals/).

The alias control matters: `value = identity(value)` must snapshot the old Result
before preparing the helper's output slots. A deliberately premature zero passes
Core admission but loses the old tag/payload on three literal cases; Reference
and all three native profiles detect it. Removing a first definition or a required
helper-output initialization is rejected by Core. These are finite controls,
not a proof for arbitrary Surface programs.

## Size and compilation results

Across eight helper exports, Core source falls from 7,789 to 5,947 bytes and C
source from 16,905 to 13,121 bytes. O0 text falls by 80–192 bytes per fixture.
O2 text and executable file sizes are unchanged. Each resource translation unit
loses another 4,531 C bytes relative to the output-only candidate, while O2 text
stays at 4,505/4,537 bytes and both ELF files stay at 21,680 bytes.

A warm, single-CPU, 21-round randomized process trial compares output-only and
lazy-local resource artifacts with the same rebuilt Core tools. The median wall
times include process startup; no frequency control or cold/project build claim
is made:

| Stage | Replace: before → after | Preserve: before → after |
| --- | ---: | ---: |
| Core check | 9.09 → 9.79 ms | 9.46 → 9.22 ms |
| Core to C | 12.53 → 15.29 ms | 14.21 → 15.04 ms |
| Clang O2 object | 116.51 → 113.23 ms | 119.90 → 115.14 ms |

The C compiler improvement does not establish an overall compiler improvement.
Core emission was slower in this trial, and removing entry facts may change
scalar join propagation; that possible cause is **unmeasured**. Do not promote
this experiment on the strength of shorter generated text. Keep the output-only
candidate separate and investigate removing terminal scalar drops while retaining
initialized slot states. Independent review of the output-only candidate remains
with Core; it is not an approval of this later experiment.

## Reproduce and preserve

Use `temporary-words/check.py --emitter lazy --suite lazy-locals`, then the
`result-alias`, `loops`, three `consumed-*` and `singletons` suites. The ordinary
resource receivers accept `--lazy-locals`; failure-scope qualification also needs
`--normal`. Build the matching Core tools and use fresh ignored artifact paths.
`mutations.py` here requires `--lake`, `--artifacts` and
`--core-tools-built-from`. `timing.py` takes retained resource artifact roots as
`--before`/`--after`, a fresh `--artifacts` root and the actual tool build revision.
The normal CLI has no lazy-local option.

The [contract](CONTRACT.md) preserves public outcomes, scalar guards, shared helper
ABI and all resource custody. Paired D70/C72 and the existing Core review remain
compatible; neither spec meaning nor Core implementation changes. Generated
source maps still come from the normal mapping machinery, but public-path and
map qualification would be required before enabling a normal compiler mode.
