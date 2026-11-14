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
separate invalid-Bool calls. Twenty focused component tests pass normal/-O; native qualification is pending.
The paired run must compare
complete bundles including metadata/licenses/headers, actual dynamic interfaces,
loaded paths and mappings. Historical tiny-object shrinkage is not a result of
this gate. Load time, useful-work speed, RSS/PSS/page faults and complete
application/dependency deployment costs remain open.
