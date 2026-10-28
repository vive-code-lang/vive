# Natural documents in the checked client

In `--canonical` mode, `01 24 CURSOR_U64BE` pages through committed document creation records. A successful reply carries reason zero, the next record ordinal as a big-endian u64, and up to six 40-byte document IDs in journal order. Start at zero and use the returned cursor until a page is empty. A cursor past the committed extent returns reason one. A retired document keeps its original place in the scan. Updates, bindings and counter records advance the cursor without adding an ID.

The example declares the scalar fields for `type Users { name: String age: Int }`, creates John with age 27 and uses the returned creation ID for every later operation. It patches age, reads after reopening the journal, updates both fields, deletes the document and reopens again to read the tombstone and retained fields. The checked Vive program owns the document state, computes IDs and history blocks, and selects each response. The native adapter reads requests and synchronizes accepted journal records. Python frames the example requests. [Runnable example](natural-example.py) · [Checked session](session.vive) · [Document operations](natural.vive)

From the repository's `core/` directory, run the following commands with the pinned Lean toolchain, a C compiler and Python 3.

```sh
lake build nativeC
tmp=$(mktemp -d)
client=../ports/defradb/bootstrap_typed_client
VIVE_STDLIB="$PWD/std" sh "$client/build.sh" "$PWD" "$tmp/build"
python3 -B "$client/natural-example.py" "$tmp/build/typed-client"
python3 -B "$client/natural-history.py" "$tmp/build/typed-client"
```

The first command-line example prints John's creation ID, the original composite CID and the tombstone CID. A journal retains one collection-version mapping, up to two named scalar fields and two document identities. A deleted identity still occupies its slot. A patch keeps the creation ID and can assign an explicit null. A delete advances the composite head and retains the field heads. [Schema mapping](natural_mapping.vive) · [History construction](natural_history.vive)

The second example compares cold native reads with records captured from Go `a19570c8`, Go `53f0e76a` and Rust `76e33a06`. The two Go pins agreed on all 23 frontiers. Rust agreed on the projected document values at all 23 stages and on 12 composite heads. For example, setting John's age to −25 twice produced Go history counts of 3, 5 and 7 across creation and the two patches. Rust recorded 3, 5 and 5. The checked client records the second write and reproduces Go's new field and composite blocks.

The fixture retains the full source pins, the original composite and field heads, and the physical block bytes from those runs. The replay checks the 35 distinct original block bodies reachable in the selected Go histories and three original 166-byte tombstones at heights 2, 3 and 4. [Captured witnesses](natural-history.json) · [Cold replay](natural-history.py)
