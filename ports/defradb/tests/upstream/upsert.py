"""Exercise filtered upsert and reopen the store after a multiple-match refusal."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from http_replication import node, query, request


def probe(writer, reader):
    def upsert(endpoint, label):
        operation = (
            'mutation { upsert_Entries(filter: {bucket: {_eq: "g"}}, '
            'add: {bucket: "g", label: "first"}, update: {label: %s}) { _docID label } }'
        ) % json.dumps(label)
        return request(endpoint, "graphql", {"query": operation})

    with TemporaryDirectory(prefix="vive-upsert-") as store:
        with node(writer, store) as endpoint:
            request(endpoint, "collections", "type Entries { bucket: String label: String }")
            [first] = upsert(endpoint, "unused")["data"]["upsert_Entries"]
            assert first["label"] == "first", first
            [updated] = upsert(endpoint, "updated")["data"]["upsert_Entries"]
            assert updated == {**first, "label": "updated"}, updated
            add_second = 'mutation { add_Entries(input: {bucket:"g", label:"second"}) { _docID label } }'
            [second] = query(endpoint, add_second)["add_Entries"]

            response = upsert(endpoint, "ambiguous")
            assert response == {
                "data": None,
                "errors": [{"message": "cannot upsert multiple matching documents"}],
            }, response

        with node(reader, store) as endpoint:
            rows = query(endpoint, "{ Entries(order: {label: ASC}) { _docID label } }")["Entries"]
            assert rows == [second, updated], rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("writer", type=Path)
    parser.add_argument("--reader", type=Path, help="binary to reopen the same store")
    args = parser.parse_args()
    probe(args.writer.resolve(), (args.reader or args.writer).resolve())
