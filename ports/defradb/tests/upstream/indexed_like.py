"""Compare public LIKE results before and after indexing a nullable string."""

import argparse
import json
from pathlib import Path

from http_replication import node, query, request


def probe(binary):
    with node(binary) as endpoint:
        request(endpoint, "collections", "type Rows { seq: Int value: String }")
        documents = [
            '{seq:1}', '{seq:2,value:null}', '{seq:3,value:""}', '{seq:4,value:"ab"}',
            '{seq:5,value:"AB"}', '{seq:6,value:"aba"}', '{seq:7,value:"abaaba"}',
        ]
        for doc in documents:
            query(endpoint, "mutation {add_Rows(input:" + doc + "){seq}}")

        results = {}
        for indexed in (False, True):
            if indexed:
                request(endpoint, "index", {"name": "by_value", "collection": "Rows", "fields": ["value"]})
            for op, pattern, expected in [
                ("_like", "%", [3, 4, 5, 6, 7]),
                ("_like", "aba%aba", [7]),
                ("_ilike", "A%B", [4, 5]),
                ("_nlike", "%%", [] if indexed else [1, 2]),
                ("_nilike", "A%B", [3, 6, 7] if indexed else [1, 2, 3, 6, 7]),
            ]:
                selection = "{Rows(filter:{value:{" + op + ":" + json.dumps(pattern) + "}}){seq value}}"
                rows = sorted(query(endpoint, selection)["Rows"], key=lambda row: row["seq"])
                assert [row["seq"] for row in rows] == expected, (indexed, op, pattern, rows)

                explain = query(endpoint, "query @explain(type: execute) " + selection)["explain"]
                scan = explain["operationNode"][0]["selectTopNode"]["selectNode"]["scanNode"]
                assert explain["executionSuccess"] and bool(scan["indexFetches"]) == indexed, explain
                results[indexed, op, pattern] = rows
        return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    original = probe(args.original.resolve())
    candidate = probe(args.candidate.resolve())
    assert candidate == original, (original, candidate)
    print(f"{len(original)} indexed and unindexed LIKE queries matched")
