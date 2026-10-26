"""Cross-open a Regolith store with the original and ported DefraDB CLIs."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from http_replication import node, query, request


def lookup(endpoint, label):
    selection = "{ Entries(filter: {label: {_eq: %s}}) { _docID seq label } }" % json.dumps(label)
    rows = query(endpoint, selection)["Entries"]
    if rows:
        plan = query(endpoint, "query @explain(type: execute) " + selection)["explain"]
        [operation] = plan["operationNode"]
        scan = operation["selectTopNode"]["selectNode"]["scanNode"]
        assert scan["indexFetches"] > 0, plan
    return rows


def create(endpoint, seq, label):
    text = "mutation { add_Entries(input: {seq: %s, label: %s}) { _docID seq label } }"
    [row] = query(endpoint, text % (seq, json.dumps(label)))["add_Entries"]
    assert (row["seq"], row["label"]) == (seq, label), row
    return row


def reopen(first, second, root):
    with node(first, root) as endpoint:
        # Collection root IDs are assigned monotonically from one. 240 is the
        # first two-byte ID in the ordinary index-key prefix (f0 00).
        schemas = " ".join(f"type Padding{i} {{ v: Int }}" for i in range(239))
        padding = request(endpoint, "collections", schemas)
        assert len({row["CollectionID"] for row in padding}) == 239
        request(endpoint, "collections", "type Entries { seq: Int label: String }")
        original = create(endpoint, 1, "before")
        request(endpoint, "index", {
            "name": "by_label", "collection": "Entries", "fields": ["label"],
        })
        assert lookup(endpoint, "before") == [original]

    # server-dump renders invalid UTF-8 lossily. The collection-240/index-1
    # prefix d/ f0 00 / 01 / therefore displays as d/ U+FFFD NUL / SOH /.
    dump = subprocess.check_output(
        [first, "server-dump", "--rootdir", root, "--no-keyring", "--log-level", "error"],
        text=True,
    )
    assert any(line.startswith("[Datastore] d/\ufffd\x00/\x01/") for line in dump.splitlines())

    with node(second, root) as endpoint:
        assert lookup(endpoint, "before") == [original]
        text = 'mutation { update_Entries(docIDs: [%s], input: {label: "after"}) { _docID seq label } }'
        [updated] = query(endpoint, text % json.dumps(original["_docID"]))["update_Entries"]
        assert updated == {**original, "label": "after"}, updated
        inserted = create(endpoint, 2, "other")

    with node(first, root) as endpoint:
        assert lookup(endpoint, "before") == []
        assert lookup(endpoint, "after") == [updated]
        assert lookup(endpoint, "other") == [inserted]
        rows = query(endpoint, "{ Entries(order: {seq: ASC}) { _docID seq label } }")["Entries"]
        assert rows == [updated, inserted], rows
        return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    original, candidate = args.original.resolve(), args.candidate.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-defra-forward-") as first:
        forward = reopen(original, candidate, Path(first))
    with tempfile.TemporaryDirectory(prefix="vive-defra-reverse-") as second:
        reverse = reopen(candidate, original, Path(second))
    assert forward == reverse, (forward, reverse)
    print(json.dumps(forward, indent=2, ensure_ascii=False))
