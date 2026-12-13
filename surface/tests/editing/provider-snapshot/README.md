# Edit a client with an external provider

The [client](fixtures/client.vive) uses `import proc` to acquire and close a ticket. The [provider](fixtures/provider.vive) declares the ticket, defines its terminal operation and imports two files. Inspection and application select the same provider. The edit revision covers both source graphs, including private bodies, unused imports and redirected paths.

## Try a checked edit

Run these commands from the repository root. They work on a temporary copy.

```sh
fixture=surface/tests/editing/provider-snapshot
d=$(mktemp -d)
cp "$fixture"/fixtures/*.vive "$d/"
./vive edit inspect "$d/client.vive" --entry choose --core-library "$d/provider.vive" \
  --context > "$d/check.json"
rev=$(python3 -c 'import json, sys; print(json.load(sys.stdin)["revision"])' < "$d/check.json")
printf '=> 3' > "$d/body"
./vive edit apply "$d/client.vive" --entry choose --core-library "$d/provider.vive" \
  --expect "$rev" --body-file "$d/body"
./vive run "$d/client.vive" --entry run --inputs 9 --core-library "$d/provider.vive"
```

The last command returns `{"status":"ok","result":[0,3]}`. Inspection includes `run` as a caller of `choose`. Inspect `run` for the provider signatures, including the `take` of the ticket. The [second replacement](resource.body) closes the ticket on both the normal path and a failed conversion. It returns the tagged pair `[1,4]` for 4 and refuses for 5.

A changed import target invalidates the revision even if its bytes match. Reinspect before applying. A successful edit reports checked admission. Run the program separately to observe behavior. See the [editor guide](../../../EDITING.md#explicit-provider-bound-command) for reader options, error handling and durability.

## Replay the calls and edit controls

The [current tests](../../component/test_resource_edits.py) replay the original [eight inputs across three stages](edit-cases.json) in Reference and through the [C caller](host.c). The C caller checks that neither output changes on refusal. The test uses `CC` and `CFLAGS` for the generated C.

```sh
python3 -m unittest surface.tests.component.test_resource_edits \
  surface.tests.component.test_provider_edit_context \
  surface.tests.component.test_resource_inspection_observation \
  surface.tests.component.test_edits
```

## Recorded qualification

The [original protocol](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/editing/provider-snapshot/README.md) links the recorded observations, tool revisions and reproduction scripts. The [snapshot contract](CONTRACT.md), [public command contract](PUBLIC.md), [transaction controls](TRANSACTIONS.md) and [independent retarget receiver](inspection-retarget/README.md) describe that study. Its source syntax, edit bodies and emission strategies belong to the recorded revisions.
