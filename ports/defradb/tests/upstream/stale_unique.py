"""Check live unique ownership, reuse after a soft delete, and cold index visibility."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from http_replication import node, query, request


def probe(writer, reader):
    schema = 'type Claim { handle: String @index(unique: true) serial: Int }'
    insert = 'mutation { add_Claim(input:{handle:"slot",serial:%d}) { _docID } }'
    with TemporaryDirectory(prefix="vive-stale-unique-") as store:
        with node(writer, store) as endpoint:
            request(endpoint, "collections", schema)
            [first] = query(endpoint, insert % 1)["add_Claim"]
            duplicate = request(endpoint, "graphql", {"query": insert % 2})
            assert duplicate.get("errors") and not duplicate.get("data"), duplicate
            query(endpoint, 'mutation { delete_Claim(docID:' + json.dumps(first["_docID"]) + ') { _docID } }')
            [replacement] = query(endpoint, insert % 2)["add_Claim"]

        with node(reader, store) as endpoint:
            rows = query(endpoint, '''{ held: Claim(filter:{handle:{_eq:"slot"}}) { _docID }
                all: Claim(showDeleted:true,order:{serial:ASC}) { _docID _deleted } }''')
            assert rows["held"] == [replacement], rows
            assert rows["all"] == [{**first, "_deleted": True}, {**replacement, "_deleted": False}], rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("writer", type=Path)
    parser.add_argument("--reader", type=Path, help="binary to reopen the same store")
    args = parser.parse_args()
    probe(args.writer.resolve(), (args.reader or args.writer).resolve())
