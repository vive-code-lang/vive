# Reader loop scope cost screen

This compares qualified **Surface** scopes with explicit Surface cleanup. It is
not a comparison with handwritten Core, an agent task or a deployment result.
Both forms match the twenty independent reader histories. The
[complete record](../../../../../docs/research/results/module-failure-loops/size-before.json)
retains source/tool pins, every native row and the raw section/symbol/dependency
replies. Reproduce with [measure.py](measure.py) and the retained artifact trees.

## Complete source, including setup

| Policy | Tokenizer | Scope client | Explicit client | Common fixture | Scope + fixture | Explicit + fixture |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| keep | o200k_base | 343 | 513 | 1,102 | 1,445 | 1,615 |
| keep | cl100k_base | 342 | 512 | 1,099 | 1,441 | 1,611 |
| replace | o200k_base | 343 | 489 | 1,102 | 1,445 | 1,591 |
| replace | cl100k_base | 342 | 488 | 1,099 | 1,441 | 1,587 |

Tiktoken 0.12.0 counts the complete clients, including domains, prototypes and
both entries. Both treatments pay for the same Core provider facade and physical
observer. Charging them once leaves about 9–11% fewer fixture-source tokens.
This inventory excludes compiler/tool installation, teaching, retrieval, tool
envelopes, reasoning, repair and task outcomes. Neither this comparator nor its
counts establish the minimum 2x Surface/Core whole-agent gate.

## Smaller generated C can still produce more machine code

All pairs use their recorded Clang 18 `-O2` commands and identical shared-library
dependencies. File length is 16,336 bytes for every executable. These are
unstripped physical test programs linked to libc, not complete deployments.

| Policy | Calls | Entry | Explicit C bytes | Scope C bytes | Explicit .text | Scope .text | Text change |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| keep | inline | run | 15,456 | 15,063 | 2,369 | 2,401 | +32 |
| keep | shared | run | 16,203 | 15,244 | 2,385 | 2,401 | +16 |
| replace | inline | run | 15,150 | 15,144 | 2,353 | 2,369 | +16 |
| replace | shared | run | 15,919 | 15,325 | 2,353 | 2,369 | +16 |
| keep | inline | early | 9,514 | 6,774 | 2,081 | 2,081 | 0 |
| keep | shared | early | 8,764 | 6,774 | 2,113 | 2,081 | −32 |
| replace | inline | early | 8,903 | 6,774 | 2,081 | 2,081 | 0 |
| replace | shared | early | 8,480 | 6,774 | 2,113 | 2,081 | −32 |

The main loop regresses under both emitters. The `vive_loop` symbol itself gains
19–31 bytes under `keep` and 21–23 under `replace`; section alignment accounts
for the different aggregate deltas. Early shared entries save 31 symbol bytes.
No compile-time, execution-time, peak-memory or deployment improvement was measured.

## Next experiment

In the keep/inline spot inspection, explicit cleanup has two physical close call
sites; scope expansion has four. Test sharing an identical finalizer-and-return
tail after a loop. A matching early tail can become `break` only when the same
typed bindings and evaluation order are preserved. Skip nested loops, preserve
all origin information, and repeat complete ordinary checking afterward.

Do not remove a foreign/output guard, move a conversion before close, or compare
different compiler flags to manufacture a win. Freeze side-effect, narrowing,
shadowing and nested-loop holdouts first. Keep the original expansion available;
measure every native row and retain losses before selecting any optimization.
