# Read an unsigned document history

Given a root CID and a set of block files, [`history.py`](history.py) prints the reachable CIDs in an order that satisfies every dependency. It visits previous heads first, then named field links in wire order. A shared ancestor appears once, and the root appears last. This gives an application order for an empty database. A live database may already have applied some of the blocks.

## Walk a three-block document

From the Vive repository root, [create and save the sample blocks](../genesis_block/README.md#create-a-two-field-document) through the end of “Save the blocks for inspection.” In the same shell, use the resulting `parent` CID and `blocks` directory.

```sh
src=ports/defradb/dag_history
out=$(mktemp -d)
sh "$src/build.sh" "$PWD/core" "$out"
python3 "$src/history.py" --library "$out/libdefra_history.so" --max-depth 2 --fuel 5 \
  "$parent" "$blocks/parent.cbor" "$blocks/field_a.cbor" "$blocks/field_b.cbor"
python3 "$src/test_history.py" "$out/libdefra_history.so"
```

The walk prints three hex CID frames, one per line. Both fields precede the parent even though the parent file came first. The [two-version fixture](test_history.py) also checks duplicate files, a missing predecessor and insufficient depth or fuel. The fixture exits silently on success.

## Choose traversal budgets

The host reads each file, computes its DAG-CBOR/SHA-256 CID from its contents and indexes its [dependency frames](edges.vive). Files can arrive in any order. The root argument is a 36-byte CIDv1 frame in hex beginning with `01711220`. Both budgets apply to the [walk](order.vive) after reading and indexing.

- `--max-depth` counts the root as level 1. The sample needs depth 2 because each link goes directly from the parent to a field.
- `--fuel` charges one unit per newly visited node and one per examined edge, including edges to previously completed nodes. The sample needs 5 units for three nodes and two edges.

A failed walk exits 1, prints the reason and CID to stderr, and emits an empty stdout. `missing` means a reachable body was absent. `invalid` means its envelope failed inspection. `depth` and `fuel` identify the exhausted budget. `cycle` indicates an edge pointing back to an active node on the traversal stack. File and argument errors exit 2.

The input profile is previously admitted unsigned LWW, counter and composite document envelopes. Vive checks structural completeness, dependency shape and tagged standard CID frames. Embedded field values stay opaque. The database caller owns schema admission, signatures, encryption and state changes. The Rust merge handler has a separate mechanism for persisting and resuming a history turn. [Inspect individual blocks](../dag_cbor_read/README.md)
