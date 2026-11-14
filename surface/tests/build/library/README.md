# Callable native libraries

`build-lib` compiles a closed Source entry into a Linux shared-library bundle
with runtime inputs, Core's generated C header and the selected Source API.

```sh
./surface/vive build-lib surface/tests/build/library/words.vive \
  --entry run --output /tmp/vive-word-library
```

Choose a new destination whose parent exists. The bundle contains `libvive.so`,
`vive_entry.h`, `api.json`, Vive license/notices and final `manifest.json`.
`--export-name vive_citrus` changes the public C symbol/header; `--calls shared` and
`--opt s` select existing lowering and size controls. The ordinary `build`
command keeps its input-specialized observation-executable behavior.

Compile callers against the generated header. Core's existing value-root ABI
returns a struct containing `ok` and result words. Read payloads only when `ok`
is true; a tagged Source error is still a normal return. The compiler builds C
against the same header and rejects unresolved required providers at linking.
No second ABI is inferred from emitted C. API metadata retains Source nominal
domains/capabilities independently of this selected native calling convention.

Closed Source scalar/outcome and normal readonly Bytes/Words exports are admitted.
Core providers, owning/host/mutable/native-record interfaces remain outside this
initial command. In particular std.utf8's explicit Core binding remains a separate
connector; this command does not silently include it. Existing output files,
directories and symlinks always refuse. Compiler/freshness failure publishes no
completed bundle; manifest-last publication does not promise directory atomicity
or crash durability. The bundle carries applicable Vive compiler/runtime notices;
it does not choose a license for application Source.

## Independent checks

The [frozen contract](CONTRACT.md), five Source/C pairs and fourteen literal calls
at `61835b376` precede implementation `dd7f4d3d7`. Initial actual CLI builds and
independent C callers pass all five programs. Five publication boundary methods
pass normal/-O; 81 units pass after merging Jeff's compiler improvements. Full
inline/shared × O2/Os, explicit symbol and actual failing/stale compiler gates
are prepared in `check.py` and remain pending until their saved report completes.

```sh
python3 -m unittest surface.tests.component.test_native_library -v
python3 -B surface/tests/build/library/check.py /tmp/vive-native-library-check \
  --revision "$(git rev-parse HEAD)"
```

The receiver pins inputs/tools, compiles the independent frozen C callers and
records every process status, artifact identity and available dynamic dependency
tables. It retires its own binaries only after consumers finish. Prebuilt Core
executable build provenance remains unknown. Neither successful C assertions nor
smaller individual artifacts establish native correctness, complete deployment
size, a performance improvement or the whole-agent token gate.
