"""Exercise selection of one GraphQL mutation on a real explicit transaction."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from http_replication import node, query, request


def probe(writer, reader):
    document = """
        mutation First { add_Notes(input: {score: 1}) { score } }
        mutation Chosen($score: Int!) { add_Notes(input: {score: $score}) { score } }
    """
    scan = "{ Notes { score } }"
    with TemporaryDirectory(prefix="vive-operation-names-") as store:
        with node(writer, store) as endpoint:
            request(endpoint, "collections", "type Notes { score: Int }")
            tx = request(endpoint, "tx", method="POST")["id"]
            body = {"query": document, "operationName": "Unknown", "variables": {"score": 7}}
            rejected = request(endpoint, "graphql", body, tx=tx)
            assert 'Unknown operation named "Unknown"' in rejected["errors"][0]["message"], rejected
            body["operationName"] = "Chosen"
            assert request(endpoint, "graphql", body, tx=tx)["data"] == {"add_Notes": [{"score": 7}]}
            assert query(endpoint, scan)["Notes"] == []
            request(endpoint, f"tx/{tx}", method="POST")
        with node(reader, store) as endpoint:
            assert query(endpoint, scan)["Notes"] == [{"score": 7}]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("writer", type=Path)
    parser.add_argument("--reader", type=Path, help="binary to reopen the committed store")
    args = parser.parse_args()
    probe(args.writer.resolve(), (args.reader or args.writer).resolve())
