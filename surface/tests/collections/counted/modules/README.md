# Counted opaque collection helpers
The [current examples and replay](../CONTRACT.md#current-clients) use the typed SDK.

## Historical packet

Issue [#330](https://github.com/vive-code-lang/vive/issues/330) extends the
existing count-loop and opaque-module features to ordinary retained-`edit`
helpers defined by the resource module. One canonical resource family and
checked provider remain required. Owning native exports remain excluded.

The independent Sources and [CASES.json](CASES.json) were frozen before
implementation at `e82c65bd2`. [CONTRACT.md](CONTRACT.md),
[CHECKPOINT.md](CHECKPOINT.md), [STATE.md](STATE.md) and [MANIFEST.json](MANIFEST.json)
retain their original preparation-time status. The user resumed on November 12;
those historical pause/UNRUN statements describe the freeze, not current work.
See [RESULTS.md](RESULTS.md) for current checks and diagnostic corrections.

Component checks use captured declaration metadata without launching a compiler:

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_count_opaque_modules surface.tests.component.test_count_module_authority
```

Run the real integration separately, using Core's pinned Lake and built
`vive`/`nativeC` tools. The output directory must not already exist:

```sh
.venv/bin/python -B surface/tests/collections/counted/modules/runtime.py /tmp/vive-count-opaque --lake /path/to/lake --cc /path/to/clang
```

This queries the actual vector provider and checks emitted Core, Reference
execution and native `-O0`/`-O2` behavior in inline/shared modes. The existing
allocator observer forces relocation, checks refusal/free/leak behavior and
unpublished trap outputs. It emits no pointer IDs, per-push transcript or direct
pretrap prefix. Finite correctness checks establish no token/performance result
or native theorem. Broader resource/host/operation composition remains open.
