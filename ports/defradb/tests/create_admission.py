"""Check that an identical create after deletion leaves the entire batch unapplied."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from http_replication import node, query, request


def probe(writer, reader):
    with TemporaryDirectory(prefix="vive-create-admission-") as store:
        with node(writer, store) as endpoint:
            request(endpoint, "collections", "type Notes { label: String }")
            [created] = query(endpoint, 'mutation { add_Notes(input: {label:"old"}) { _docID } }')["add_Notes"]
            doc_id = created["_docID"]
            query(endpoint, f"mutation {{ delete_Notes(docID: {json.dumps(doc_id)}) {{ _docID }} }}")

            batch = 'mutation { add_Notes(input: [{label:"new"}, {label:"old"}]) { _docID } }'
            response = request(endpoint, "graphql", {"query": batch})
            assert response == {
                "data": None,
                "errors": [{"message": f"a document with the given ID has been deleted. DocID: {doc_id}"}],
            }, response

        with node(reader, store) as endpoint:
            rows = query(endpoint, "{ Notes { _docID } all: Notes(showDeleted: true) { _docID label _deleted } }")
            assert rows == {"Notes": [], "all": [{"_docID": doc_id, "label": "old", "_deleted": True}]}, rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("writer", type=Path)
    parser.add_argument("--reader", type=Path, help="binary to reopen the same store")
    args = parser.parse_args()
    probe(args.writer.resolve(), (args.reader or args.writer).resolve())
