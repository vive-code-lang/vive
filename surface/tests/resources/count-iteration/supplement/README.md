# Informed unsigned transport aliases

These four rows were authored after implementation. They supplement the
original 75 histories / 45 refusals; they do not replace or enlarge that frozen
corpus. [Literal inputs and complete expected observations](aliases.json) are
independent of compiler output. Execution was pending at the fixture freeze;
the separate replay now passes at Source `1f9f26258` / actual Core `a60355743`.

| Source entry | Input words | Required public outcome |
| --- | --- | --- |
| M1 `run`, domain N = 0..4 | `[4294967296]` | `false/[]/fault:null` |
| M1 `run`, domain N = 0..4 | `[4294967297]` | `false/[]/fault:null` |
| Reader `run`, domain Count = 0..3 | `[4294967296,0,0]` | `false/[]/fault:null` |
| Reader `run`, domain Count = 0..3 | `[4294967297,0,0]` | `false/[]/fault:null` |

The values fit unsigned 64-bit transport and exceed their declared entry domains.
Rejection must precede provider calls and output publication. Truncating them
to 32 bits would produce zero or one, both valid small arguments. The existing
UINT64_MAX case can miss that mistake because its low 32 bits also exceed the
domain. These cases test that specific boundary, without proposing a new numeric
representation or claiming complete range coverage.

Both Source copies retain their exact preimplementation Git bytes. The ordinary
success provider uses `[2,3,5]`, including M1's unused provider. The native
observer must report no callbacks or live file, absent open/close/token fields,
and untouched `[91]` or `[91,92,93]` outputs. A Fault, crash, timeout, changed
sentinel or provider action fails; none substitutes for a modeled rejection.

The planned separate replay reuses the qualified Source/Core/C products with
their original pins. Both call styles and O0/O2/fatal sanitizers require eight
Reference observations, 24 native observations and 12 new C builds. Reused
products are not fresh Source emissions or nativeC translations. Retain exact
commands, physical observations, first failures and last-consumer retirement.

`../alias_runtime.py` implements that separate replay. Its intake requires the
sealed primary report at Source `df1622d50` / actual Core build `a60355743`, with
the original retained physical products. Select an explicit producer revision,
this fixture's freeze revision and a fresh ignored output directory; inspect
`python3 ../alias_runtime.py --help` from this directory for the required flags.
The primary report is checked before and after the supplement and remains
unchanged. The seal binds the declared program, inputs, tools, raw streams and
output retirement to the independently captured setup. The committed optimized-
Python replay passes all 70 actors, eight Reference and 24 native observations;
all 12 new binaries were retired. [Summary and release-backed raw evidence](../../../../../docs/research/results/surface-count-resource/supplement-summary.json)
Pure binding tests remain separate from those actual client observations.

These are finite informed checks. Broader resources, SSH, concurrency, native
refinement and complete agent-cost/performance/size gates remain separate.
