# Optional compact native libraries

`build-lib --link-layout compact` selects a smaller-layout ELF recipe independently
of source lowering and C optimization:

```sh
./surface/vive build-lib surface/tests/build/library/words.vive \
  --entry run --link-layout compact --output /tmp/vive-compact-words
```

The option also applies to `--entries` groups and existing admitted provider
builds. It grants no new source/native authority. Omitting it retains the
ordinary flags and manifest shape. Explicit compact manifests add `link_layout`
with `transform_flags` (`--strip-all`, `-z noseparate-code`) and separate
`diagnostic_flags` (`--fatal-warnings`). An unsupported linker fails without
fallback; existing freshness/no-replacement/manifest-last rules still apply.
Use the generated header and retained dynamic exports. Ordinary debugging/symbol
information is stripped. Readonly data can share executable pages; this choice
changes ELF placement, not Source meaning or Core transport.

[The frozen paired plan](CONTRACT.md) at `82015fcd6` reuses four Source graphs,
auto/shared lowering and two layout arms: 16 O2 bundles, 24 success calls and four
separate invalid-Bool calls. [Bounded native qualification](QUALIFIED.json) passes at `8a31168be`: 16 paired
O2 bundles, 24 reused successes and four separate invalid-Bool failures. All 190
commands and runner/supervisor exit 0; actual 16 CC/16 linker invocations and
161 unchanged project imports are retained. Generated inputs, APIs, headers,
call plans, dynamic interfaces, loaded paths and stack/RELRO protection agree.

| Workload | Default library | Compact library | Complete bundle saving |
| --- | ---: | ---: | ---: |
| Record pair | 14,808 B | 5,832 B | 8,781 B |
| Result output | 14,736 B | 5,832 B | 8,709 B |
| Outcome input | 14,736 B | 5,832 B | 8,709 B |
| Count pair | 14,816 B | 5,832 B | 8,789 B |

Each auto/shared pair has the same saving. Complete bundle accounting includes
195 additional bytes of compact recipe metadata; allocated bundle savings are
8,192 bytes each. No `.rodata` section occurs in these optimized workloads, so
they do not demonstrate an actual `.rodata` permission change. The option's
broader executable-readonly-page tradeoff still applies. All 32 owned ELF files
were retired after consumers (458,752 allocated bytes).

The [first preflight and host inventory correction](HOST-INVENTORY.md) remain
separate. This host resolves glibc package identity and declared licenses but
lacks installed license text; that platform/deployment item remains **open**.
Platform libraries are inventoried separately, not delivered in the Vive bundle.
[Verified 289-member retention](../../../../docs/research/results/compact-layout-linux.json)
preserves original inputs, failed preparation and successful bounded results. Load time, useful-work speed, RSS/PSS/page faults and
complete application/dependency deployment costs remain open. These file results
do not establish a default optimum, native theorem or whole-agent token gain.
