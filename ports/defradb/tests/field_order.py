"""Exercise stable multi-field ordering before and after building and reopening an index."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.parse import urlsplit

from http_replication import node, query, request


def observe(url, indexed):
    results = []
    for band, score in (("ASC", "DESC"), ("DESC", "ASC")):
        prefix = "{band:" + band + "}"
        full = prefix + ",{score:" + score + "}"

        def select(order):
            return "OrderProbe(filter:{band:{_gte:0}},order:[" + order + "]){name band score _docID}"

        source = query(url, "{" + select(prefix) + "}")["OrderProbe"]
        actual = query(url, "{" + select(full) + "}")["OrderProbe"]
        by_score = sorted(source, key=lambda row: (row["score"] is not None, row["score"]),
                          reverse=score == "DESC")
        expected = sorted(by_score, key=lambda row: row["band"], reverse=band == "DESC")
        assert len(actual) == 6 and actual == expected
        plan = json.dumps(query(url, "query @explain{" + select(full) + "}"))
        assert '"orderNode"' in plan and ('"OrderProbe_band_ASC"' in plan) == indexed
        results.append(actual)
    return results


def probe(binary):
    with TemporaryDirectory() as root:
        store = Path(root)
        with node(binary, store) as url:
            request(url, "collections", "type OrderProbe { name:String! band:Int score:Int }")
            for name, band, score in (("missing", 0, ""), ("null", 0, ",score:null"),
                                      ("twin-a", 0, ",score:4"), ("twin-b", 0, ",score:4"),
                                      ("low", 1, ",score:-1"), ("high", 1, ",score:7")):
                fields = f'name:{json.dumps(name)},band:{band}{score}'
                query(url, "mutation{add_OrderProbe(input:{" + fields + "}){_docID}}")
            scan = observe(url, False)
        with node(binary, store) as url:
            assert observe(url, False) == scan
            subprocess.run([binary, "--url", urlsplit(url).netloc, "client", "index", "new",
                            "--collection", "OrderProbe", "--fields", "band"], check=True)
            indexed = observe(url, True)
        with node(binary, store) as url:
            assert observe(url, True) == indexed


if __name__ == "__main__":
    probe(Path(sys.argv[1]).resolve())
