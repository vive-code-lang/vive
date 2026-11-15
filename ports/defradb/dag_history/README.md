# Read an unsigned document history

Use this reader to traverse the supported unsigned document history. Its example exercises the checked reader directly. `history.py` prints the binary CIDs of a root and its reachable document blocks in the order in which their dependencies are ready. It follows the previous heads first, then the named field links in wire order. Shared ancestors are emitted once.

```sh
src=ports/defradb/dag_history
out=$(mktemp -d)
sh "$src/build.sh" core "$out"
python3 "$src/test_history.py" "$out/libdefra_history.so"
python3 "$src/history.py" --library "$out/libdefra_history.so" --max-depth 128 --fuel 8192 \
    "$root_cid_hex" parent.cbor age.cbor previous-parent.cbor previous-age.cbor
```

The host reads the supplied files once. Vive computes each file's DAG-CBOR/SHA-256 CID from its actual contents, locates its dependency frames and plans the walk. Files can be supplied in any order. The walk starts from the requested binary CID. A missing or invalid reachable block prints its CID to stderr and exits with status 1. The command publishes no partial order on a failed walk.

The depth limit counts the root as one. The work budget charges one unit to visit a new node and one to examine each edge, including an edge pointing to an already completed node. The limits apply to traversal after reading and indexing the input files. The explicit stack and per-node visitation marks also detect a cyclic edge table. Ordinary immutable content-addressed files supply acyclic histories. The command stops at its limits. The Rust merge handler separately supports yielding a history turn and resuming from persisted work.

This reader expects unsigned, previously admitted LWW, counter and composite document envelopes. It checks structural completeness, the supported dependency shape and tagged standard CID frames. Embedded field values stay opaque. Schema admission, signature and encryption handling, and mutation of live database state belong to the database caller. A ready order describes how to apply a cold set of blocks. An existing database can already have applied some of those dependencies.
