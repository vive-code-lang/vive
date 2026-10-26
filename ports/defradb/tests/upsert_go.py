"""Check Go-compatible upsert results and commit history across a cold restart."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from http_replication import node, query, request


def probe(writer, reader):
    with TemporaryDirectory(prefix="vive-go-upsert-") as store:
        with node(writer, store) as endpoint:
            request(endpoint, "collections", "type Notes { label: String score: Int }")
            fields = "_docID label score"
            initial = query(endpoint, 'mutation { upsert_Notes(filter:{label:{_eq:"other"}}, '
                            'add:{label:"kept",score:7}, update:{score:8}) { ' + fields + " } }")
            assert initial["upsert_Notes"] == [], initial
            [row] = query(endpoint, "{ Notes { " + fields + " } }")["Notes"]
            doc_id = row["_docID"]
            commits = f'{{ _commits(docID:"{doc_id}") {{ cid fieldName height }} }}'
            previous = query(endpoint, commits)["_commits"]
            operations = """mutation Selected { update_Notes(filter:{label:{_eq:"kept"}},
                input:{score:99}) { score } }
                mutation Invalid($u:NotesMutationInputArg) { ...BadUpdate }
                fragment BadUpdate on Mutation { upsert_Notes(filter:{label:{_eq:"kept"}},
                add:{label:"unused"},update:$u) { score } }"""
            refused = request(endpoint, "graphql", {"query": operations, "operationName": "Selected"})
            assert refused.get("errors") and not refused.get("data"), refused
            assert query(endpoint, commits)["_commits"] == previous
            for update, expected in [("{}", ["_C"]), ("{score:7}", ["_C", "score"])]:
                mutation = ('mutation { upsert_Notes(filter:{label:{_eq:"kept"}}, add:{label:"unused"}, '
                            'update:' + update + ") { " + fields + " } }")
                assert query(endpoint, mutation)["upsert_Notes"] == [row]
                after = query(endpoint, commits)["_commits"]
                old_cids = {c["cid"] for c in previous}
                added = [c["fieldName"] for c in after if c["cid"] not in old_cids]
                assert sorted(added) == expected and len(after) == len(previous) + len(expected), after
                previous = after
        with node(reader, store) as endpoint:
            assert query(endpoint, "{ Notes { " + fields + " } }")["Notes"] == [row]
            assert query(endpoint, commits)["_commits"] == previous


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("writer", type=Path)
    parser.add_argument("--reader", type=Path, help="binary to reopen the same store")
    args = parser.parse_args()
    probe(args.writer.resolve(), (args.reader or args.writer).resolve())
