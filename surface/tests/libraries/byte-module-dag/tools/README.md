# Editing a shared byte dependency

An edit to an imported function can change every caller while leaving the
callable interface unchanged. Inspect the caller with `vive context
--dependencies` to see the selected bodies. Edit the function in the file
that defines it. Use the revision returned by `vive edit inspect` for that
file and entry.

From the repository root, choose a new output directory.

```sh
python3 surface/tests/libraries/byte-module-dag/tools/run.py /tmp/vive-byte-edits
```

The [runner](run.py) edits temporary copies, exercises stale and invalid
edits, then calls the [ordinary replay](../README.md#replay) with the
six edited histories. The [contract](CONTRACT.md) describes which
declarations affect the caller and which edits need a fresh revision.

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
