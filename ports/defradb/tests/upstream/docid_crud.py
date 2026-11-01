"""Compare GraphQL reads and mutations that parse document IDs."""

import argparse
import json
from pathlib import Path

from http_replication import node, query, request


def probe(binary):
    with node(binary) as endpoint:
        request(endpoint, "collections", "type Notes { label: String }")
        rows = []
        for label in ("one", "two"):
            mutation = 'mutation { add_Notes(input:{label:%s}) { _docID label } }' % json.dumps(label)
            [row] = query(endpoint, mutation)["add_Notes"]
            rows.append(row)

        doc_id = rows[0]["_docID"]
        uuid = doc_id.split("-", 1)[1]
        observations = {}

        def run(name, operation):
            result = request(endpoint, "graphql", {"query": operation})
            observations[name] = result
            return result

        def lookup(name, ids):
            return run(name, "{Notes(docIDs:" + json.dumps(ids) + "){_docID label}}")

        assert lookup("canonical", [doc_id])["data"]["Notes"] == rows[:1]
        for name, spelling, expected in [
            ("hex", "f01-" + uuid, rows[:1]),
            ("overlong", "f8100-" + uuid, rows[:1]),
            ("invalid_version", "f818004-" + uuid, []),
            ("bad_uuid", "bae-wrong", []),
        ]:
            assert lookup(name, [spelling]) == {"data": {"Notes": expected}}

        # A malformed first ID must not prevent a later valid mutation.
        ids = json.dumps(["not-an-id", doc_id])
        updated = {**rows[0], "label": "updated"}
        response = run("update", 'mutation{update_Notes(docIDs:%s,input:{label:"updated"}){_docID label}}' % ids)
        assert response == {"data": {"update_Notes": [updated]}}
        assert lookup("after_update", [doc_id]) == {"data": {"Notes": [updated]}}
        ids = json.dumps(["not-an-id", rows[1]["_docID"]])
        assert run("delete", "mutation{delete_Notes(docIDs:%s){_docID label}}" % ids) == {
            "data": {"delete_Notes": rows[1:]}
        }
        assert run("after_delete", "{Notes(order:{label:ASC}){_docID label}}") == {"data": {"Notes": [updated]}}
        return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", nargs="?", type=Path)
    args = parser.parse_args()
    baseline = probe(args.original.resolve())
    if args.candidate:
        actual = probe(args.candidate.resolve())
        assert actual == baseline, (baseline, actual)
    print(json.dumps(baseline, indent=2, ensure_ascii=False))
