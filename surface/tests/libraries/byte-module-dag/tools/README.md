# Editing a shared byte library

A private helper can change the behavior of every caller that imports it while preserving their public signatures. The editor tracks the complete source graph, so an edit request made before the helper changed becomes stale. This fixture exercises a diamond, where two callers share one helper, and a client that imports both `std.bytes` and `std.be`. [Module fixtures](../README.md) · [Editor guide](../../../../EDITING.md)

## Check the current compiler

From the repository root after [building the compiler](../../../../README.md), run the component suite.

```sh
python3 -m unittest surface.tests.component.test_byte_module_dag
```

The [tests](../../../component/test_byte_module_dag.py) reload changed dependencies, check that aliases resolve to the same declaration and exercise both `inline` and `shared` emission. For a provider failure, check which imported module declares the operation and which provider the client supplies. [Provider selection](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/README.md#choose-a-module-and-provider)

## Inspect the original edit replay

The [frozen cases](CASES.json) cover eight editor events. Editing a common helper changed both callers. Editing a domain, even an unused one, invalidated an earlier root revision. The editor refused stale requests, invalid replacements and attempts to select an imported body through a qualified root name. After an edit, the diamond's later trap preserved its first write, and the sibling client's ordinary refusal preserved its preceding fill.

The Linux run completed 81 commands, comprising 74 successes and seven expected refusals with exit code 2. Six edited histories produced 12 reference and 24 native observations under both emission strategies and GCC O0/O3. These histories have their own expectations, separate from the parent fixture's original 19. The [retention summary](../../../../../docs/research/results/source-byte-module-dag-tools-linux.json) records the command, each refusal, input revisions and recovery.

The run used input freeze `954eea5fe` plus a locally captured producer, compiler sources from `004915250` and prebuilt Core tools. Of 88 captured files, 87 match producer commit `0850cf57e`. The parent README matches the input freeze. Recovery commit `f1bbed9f6` records the archive. The historical [runner](run.py) expects the original source edits, the original standard library layout and a fixed Linux Lake path. Supplying today's HEAD only identifies the checkout. For the original observations, restore the [Vive release asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/source-byte-module-dag-tools-linux-20261113.tar.gz) and run its saved reader.

```sh
python3 scripts/artifacts.py restore source-byte-module-dag-tools-linux --from release
saved=.research-cache/evidence/pattern-in-scope/source-byte-module-dag-tools-linux-20261113
python3 -O "$saved/review_saved.py" "$saved"
```

The reader checks the archived source snapshots, command statuses and outputs. For the archive format and download prerequisites, see the [restore guide](../../../../../docs/artifacts/README.md).
