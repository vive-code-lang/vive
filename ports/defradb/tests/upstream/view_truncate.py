"""Check that whole-collection truncate clears only the targeted materialized view."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from http_replication import node, query, request


def check_rows(endpoint, expected):
    data = query(endpoint, "{Users{name} Target{name} Sibling{name} Virtual{name}}")
    actual = {name: sorted(row["name"] for row in documents) for name, documents in data.items()}
    assert actual == expected, (actual, expected)


def truncate(endpoint, name):
    result = query(endpoint, f"mutation {{ truncate_{name} }}")
    assert result[f"truncate_{name}"] is True, result


def probe(writer, reader):
    names = ["Fred", "John"]
    all_rows = dict.fromkeys(["Users", "Target", "Sibling", "Virtual"], names)
    without_target = {**all_rows, "Target": []}
    with TemporaryDirectory(prefix="vive-view-truncate-") as root:
        with node(writer, root) as endpoint:
            request(endpoint, "collections", "type Users { name: String }")
            for view, materialized in [("Target", True), ("Sibling", True), ("Virtual", False)]:
                sdl = f"type {view} @materialized(if: {str(materialized).lower()}) {{ name: String }}"
                [version] = request(endpoint, "view", {"Query": "Users { name }", "SDL": sdl})
                assert version["IsMaterialized"] == materialized, version
            query(endpoint, 'mutation { add_Users(input: [{name: "John"}, {name: "Fred"}]) { name } }')
            check_rows(endpoint, {**all_rows, "Target": [], "Sibling": []})
            request(endpoint, "view/refresh", {})
            check_rows(endpoint, all_rows)
            truncate(endpoint, "Target")
            check_rows(endpoint, without_target)
        with node(reader, root) as endpoint:
            check_rows(endpoint, without_target)
            truncate(endpoint, "Virtual")
            check_rows(endpoint, without_target)
            request(endpoint, "view/refresh?name=Target", {})
            check_rows(endpoint, all_rows)
            truncate(endpoint, "Users")
            check_rows(endpoint, {**all_rows, "Users": [], "Virtual": []})
            request(endpoint, "view/refresh", {})
            check_rows(endpoint, dict.fromkeys(all_rows, []))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--reader", type=Path, help="optional binary for reopening the same store")
    args = parser.parse_args()
    probe(args.binary.resolve(), (args.reader or args.binary).resolve())
