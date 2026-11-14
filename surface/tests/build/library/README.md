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

Optional [`--link-layout compact`](../compact-layout/README.md) selects a separate
ELF packaging recipe; omitted-option behavior remains unchanged. Its qualification
and complete bundle costs are tracked separately from this original cohort.

Compile callers against the generated header. Core's existing value-root ABI
returns a struct containing `ok` and result words. Read payloads only when `ok`
is true; a tagged Source error is still a normal return. The compiler builds C
against the same header and rejects unresolved required providers at linking.
No second ABI is inferred from emitted C. API metadata retains Source nominal
domains/capabilities independently of this selected native calling convention.

Closed Source scalar/outcome and normal readonly Bytes/Words exports are admitted.
Core providers require the separate [frozen-provider mode](../library-provider/README.md);
owning/host/mutable/native-record interfaces remain outside this initial command. std.utf8's explicit Core binding uses that separate mode; it is never silently included. Existing output files,
directories and symlinks always refuse. Compiler/freshness failure publishes no
completed bundle; manifest-last publication does not promise directory atomicity
or crash durability. The bundle carries applicable Vive compiler/runtime notices;
it does not choose a license for application Source.

## Independent checks

The [frozen contract](CONTRACT.md), five Source/C pairs and fourteen literal calls
at `61835b376` precede implementation `dd7f4d3d7`. Initial actual CLI builds and
independent C callers pass all five programs. The final receiver at `f5cc5a65a` passes20 inline/shared × O2/Os bundles plus
one explicit `vive_citrus` symbol. Twenty-one independent C consumers assert59
reused calls. All118 command statuses match expectations (106zero,9tool-error3,
3rejection2); the actual compiler records21successful builds, intentional exit7
and the staged-source mutation control. Twelve refusals preserve existing
artifacts or publish no completed bundle. All42 ELF outputs retired:634,720
logical/688,128 allocated bytes. Twelve targeted methods pass normal/-O,
81units pass, and the corrected broad Source suite passes1,914methods.

The first receiver correctly rejects the frozen unprefixed citrus assumption;
[the explicit correction](SYMBOL-CORRECTION.md) preserves its failed report.
The second report completes all assertions but its outer tool exits143 without
an exit sidecar. A third isolated run has both actual child/supervisor exit0 and
a saved exit file. These attempts remain separate; the second is not relabeled
as a clean process pass. Final raw receipts are in
`/tmp/vive-native-library-runtime-403-third`; verified retention is linked below.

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

### Retained Linux build-lib receipts

The immutable [private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains `native-library-linux-20261114.tar.gz`: 353 outer members / 2,412,206 bytes
(810,515 compressed), SHA256
`afada1a8254697e04a428321ce763b34f9f40cb8f364110e44cbfe2078b74b67`. All315 original guarded source captures remain lossless
in one nested archive, with original paths/modes and exact report identities.
Saved inspection compares them to their original run Git blobs, including all
36 repeated frozen Source/C/cases/contract comparisons. Raw negative symlinks
remain uninterpreted archive metadata; the reader never extracts or follows them.

The first run exits1 after20 default bundles when `citrus` hits Core's existing
`vive_` namespace fence. The correction uses `vive_citrus` positively and retains
`citrus` negatively, with frozen numerical fixtures and Core fence unchanged.
The second report passes118 commands, but its enclosing tool exits143 and no
child-exit sidecar exists. The third standalone run has saved child0 and
Root-confirmed enclosing0:106 command exits0, nine expected3 and three expected2.
Its21 C consumers assert59 reused frozen calls; individual raw values are not
logged. Twelve refusal/control histories remain separate. All42 owned ELF were
retired634,720 logical/688,128 allocated bytes. Repeated runs add no new holdouts.

Fresh download, exact outer bytes/modes/hashes, isolated standard restore and
optimized saved inspection exit0, without a target/runtime rerun. Original
namespace, six legacy-wording subtests and transient quoting failures remain
verbatim; the corrected broad suite reports1914 methods OK (including its retained
internal git-timeout diagnostic). [Compact summary](../../../../docs/research/results/native-library-linux.json).

Run from the repository root:

```sh
python3 scripts/artifacts.py restore native-library-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/native-library-linux-20261114/review_saved.py \
  .research-cache/evidence/pattern-in-scope/native-library-linux-20261114
```

Prebuilt executable build provenance remains unknown; exact hashes and current
Core/lexer source pins stay distinct. No native theorem, performance, deployment,
binary-size or whole-agent result follows. Original captures and shared Core/tool
caches remain untouched; retention generated no Rust output.
