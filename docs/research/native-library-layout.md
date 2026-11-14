# Native library layout: a bounded size lead

## Qualified opt-in follow-up

The later [compact bundle gate](../../surface/tests/build/compact-layout/README.md)
at `8a31168be` qualifies an explicit `build-lib --link-layout compact` option,
with defaults unchanged. Eight matched pairs (16 O2 bundles) preserve generated
inputs, API/headers, dynamic interfaces and mapping/protection checks through
28 reused generated-header calls. Complete delivered bundles save 8,709–8,789
bytes after 195 additional metadata bytes. This is separate from the historical
object-only probe below. Platform license text is missing on the measured host
and remains open, as do load/runtime/RSS and complete deployment costs.

## Historical identical-object probe

The first callable-library work exposed substantial ELF overhead in tiny workers.
A local linker-only probe reused **one identical `-Os` PIC object** for the checked
word-sum worker; no Source, Core procedure or machine-code optimization changed.
The independent frozen word caller passed its three assertions for each output.

| Link recipe | Shared-library file bytes |
| --- | ---: |
| Existing section-GC layout | 14,736 |
| Same layout, stripped symbols | 14,024 |
| Stripped, `-z noseparate-code` | 5,832 |
| Stripped, `--rosegment` | 14,024 |

The smallest artifact is 8,904 bytes smaller (about 60%). This is a library
component measurement, **not** complete bundle/dependency size, a language
comparison, runtime/compile speedup or the agent-token gate. All recipes linked
the same object and retained the public `vive_total` symbol. The recorded program
headers contain no writable-executable LOAD segment. The smallest recipe changes
code/read-only-data segmentation, so it is not the default mapping policy.
`--rosegment` produced no further size benefit beyond stripping in this example.

Do not promote the compact recipe from one word worker. A later S6 experiment
should compare complete bundles and dependencies, preserved exports/relocations,
normal and error outcomes, mapping policies and actual loading across supported
linkers. Keep current default/size controls and the generated Core ABI unchanged
until that evidence supports a deliberate choice.

Raw local commands, tool versions, headers, symbol tables, object identity and
assertion exits are in `/tmp/vive-library-link-layout-probe-404/report.json`.
The small object and associated generated C/header are retained as experiment
inputs; eight completed trial binaries were retired. Source associations were
copied after linking and are labeled accordingly. This is development research,
not a frozen qualification; release retention remains pending. The owning
[build-library guide](../../surface/tests/build/library/README.md) records the
separately qualified public command.
