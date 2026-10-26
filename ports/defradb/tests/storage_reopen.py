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


def index_keys(binary, root):
    dump = subprocess.check_output(
        [binary, "server-dump", "--rootdir", root, "--no-keyring", "--log-level", "error"],
        text=True,
    )
    # server-dump displays d/ f0 00 / 01 / with a replacement character for f0.
    prefix = "[Datastore] d/\ufffd\x00/\x01/"
    return {line.rsplit(" (", 1)[0] for line in dump.splitlines() if line.startswith(prefix)}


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

    [before_key] = index_keys(first, root)
    assert "before" in before_key, before_key

    with node(second, root) as endpoint:
        assert lookup(endpoint, "before") == [original]
        text = 'mutation { update_Entries(docIDs: [%s], input: {label: "after"}) { _docID seq label } }'
        [updated] = query(endpoint, text % json.dumps(original["_docID"]))["update_Entries"]
        assert updated == {**original, "label": "after"}, updated
        inserted = create(endpoint, 2, "other")

    postings = index_keys(second, root)
    assert before_key not in postings, postings
    updated_key = before_key.replace("before", "after")
    assert updated_key in postings, postings
    [inserted_key] = postings - {updated_key}
    assert "other" in inserted_key, inserted_key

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
