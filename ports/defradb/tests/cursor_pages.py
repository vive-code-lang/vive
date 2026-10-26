"""Compare public cursor pages for a reader who can see only part of a collection."""

import argparse
import base64
import json
from pathlib import Path
import subprocess
from urllib.parse import urlsplit

from http_replication import node, query, request


POLICY = """name: cursor_visibility
resources:
  - name: rows
    permissions:
      - name: read
        expr: reader
      - name: update
        expr: updater
      - name: delete
        expr: deleter
    relations:
      - name: reader
        types: [actor]
      - name: updater
        types: [actor]
      - name: deleter
        types: [actor]
"""


def probe(binary):
    with node(binary, document_acp="local") as endpoint:
        owner = json.loads(subprocess.check_output(
            [binary, "identity", "new", "--type", "secp256k1", "--output", "json"]
        ))["PrivateKey"]

        def cli(*args, signed=False):
            cmd = [binary, "--url", urlsplit(endpoint).netloc, "client"]
            if signed:
                cmd.extend(["--identity", owner])
            return subprocess.check_output(cmd + list(args), text=True, timeout=20)

        policy = json.loads(cli("acp", "document", "policy", "add", POLICY, signed=True))["PolicyID"]
        schema = f'type Rows @policy(id:"{policy}",resource:"rows") {{ name: String rank: Int }}'
        cli("collection", "add", schema, signed=True)
        for rank, name in enumerate("ABCDE"):
            mutation = f'mutation{{add_Rows(input:{{name:"{name}",rank:{rank}}}){{name}}}}'
            if name in "AD":
                query(endpoint, mutation)
            else:
                added = json.loads(cli("query", mutation, signed=True))
                assert added["data"]["add_Rows"] == [{"name": name}], added
        owner_rows = json.loads(cli("query", "{Rows(order:{rank:ASC}){name}}", signed=True))
        assert [row["name"] for row in owner_rows["data"]["Rows"]] == list("ABCDE"), owner_rows

        results = {}
        for indexed in (False, True):
            if indexed:
                cli("index", "new", "--collection", "Rows", "--fields", "rank")
            else:
                ranked = "{ _cursor { Rows(order:{rank:ASC},first:1) { name } } }"
                errors = request(endpoint, "graphql", {"query": ranked})["errors"]
                assert [e["message"] for e in errors] == ["no supporting index for cursor order field"]
            order = "rank" if indexed else "_docID"
            visible = query(endpoint, "{Rows(order:{" + order + ":ASC}){name}}")["Rows"]
            names = [row["name"] for row in visible]
            assert sorted(names) == ["A", "D"], names

            def page(args, expected_names, has_next, has_prev):
                fields = f'Rows(order:{{{order}:ASC}}, {args}){{_docID name rank}}'
                body = query(endpoint, "{ _cursor { " + fields +
                             " _pageInfo { hasNext hasPrev startCursor endCursor } } }")["_cursor"]
                rows, info = body["Rows"], body["_pageInfo"]
                assert [row["name"] for row in rows] == expected_names, (indexed, args, body)
                assert (info["hasNext"], info["hasPrev"]) == (has_next, has_prev), (indexed, args, body)
                for key, index in [("startCursor", 0), ("endCursor", -1)]:
                    token = info.get(key)
                    if rows:
                        data = json.loads(base64.urlsafe_b64decode(token + "=" * (-len(token) % 4)))
                        assert data["d"] == rows[index]["_docID"], (key, data, rows)
                    else:
                        assert token is None, (key, token)
                results[f"{indexed}/{args}"] = body
                return info

            first = page("first:1", names[:1], True, False)
            page("first:1,after:" + json.dumps(first["endCursor"]), names[1:], False, True)
            last = page("last:1", names[1:], False, True)
            page("last:1,before:" + json.dumps(last["startCursor"]), names[:1], True, False)
            page("first:2", names, False, False)
            page("first:0", [], True, False)
            page("last:0", [], False, True)
        return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", nargs="?", type=Path)
    args = parser.parse_args()
    baseline = probe(args.original.resolve())
    if args.candidate:
        actual = probe(args.candidate.resolve())
        assert actual == baseline, (baseline, actual)
    print(f"{len(baseline)} indexed and unindexed GraphQL cursor pages passed")
