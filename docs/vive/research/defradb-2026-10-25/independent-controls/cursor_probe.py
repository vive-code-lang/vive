"""Check cursor page metadata on the same immutable dataset as an unpaged query."""
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import time
import urllib.request


binary = os.environ["DEFRA_PROBE_BINARY"]
records = {}
policy = """name: cursor_visibility
description: Cursor page probe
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


def cli(args, owner=None):
    command = [binary, "--url", endpoint, "client"]
    if owner:
        command += ["--identity", owner]
    result = subprocess.run(command + args, capture_output=True, text=True, timeout=20)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return result.stdout


def query(label, source):
    request = urllib.request.Request(
        f"http://{endpoint}/api/v0/graphql",
        data=json.dumps({"query": source}).encode(),
        headers={"Content-Type": "application/json"},
    )
    with urllib.request.urlopen(request, timeout=10) as response:
        body = json.load(response)
        records[label] = {"query": source, "status": response.status, "body": body}
    if "errors" in body:
        raise RuntimeError((label, body["errors"]))
    return body["data"]


def page(label, collection, order, size, token=None):
    after = f",after:{json.dumps(token)}" if token is not None else ""
    fields = f"{collection}(order:{{{order}:ASC}},first:{size}{after}){{_docID name {order}}}"
    info = "_pageInfo{hasNext endCursor}"
    return query(label, "{_cursor{" + fields + " " + info + "}}")["_cursor"]


def run_probe():
    identity = subprocess.run(
        [binary, "identity", "new", "--type", "secp256k1", "--output", "json"],
        check=True, capture_output=True, text=True,
    )
    owner = json.loads(identity.stdout)["PrivateKey"]
    policy_id = json.loads(cli(["acp", "document", "policy", "add", policy], owner))["PolicyID"]
    cli(["collection", "add", f'type Rows @policy(id:"{policy_id}",resource:"rows")'
         ' { name:String rank:Int } type Ties { name:String rank:Int }'
         ' type Numbers { name:String value:Float64 }'], owner)
    for i, name in enumerate(["A", "B", "C", "D"]):
        add = f'mutation{{add_Rows(input:{{name:"{name}",rank:{i}}}){{name}}}}'
        if name in ("B", "C"):
            reply = json.loads(cli(["query", add], owner))
            if "errors" in reply:
                raise RuntimeError(reply["errors"])
        else:
            query("setup_" + name, add)
        query("setup_tie_" + name,
              f'mutation{{add_Ties(input:{{name:"{name}",rank:{int(name == "D")}}}){{name}}}}')
    reference = "{Rows(order:{rank:ASC}){_docID name rank}}"
    ordinary = "{Rows(order:{rank:ASC},limit:2){_docID name rank}}"
    ordinary_offset = "{Rows(order:{rank:ASC},offset:1,limit:1){_docID name rank}}"
    query("visible_before_index", reference)
    query("limit_two_before_index", ordinary)
    query("offset_one_before_index", ordinary_offset)
    for coll in ("Rows", "Ties"):
        cli(["index", "new", "--collection", coll, "--fields", "rank"])
    query("visible_after_index", reference)
    query("limit_two_after_index", ordinary)
    query("offset_one_after_index", ordinary_offset)
    records["owner_after_index"] = json.loads(cli(["query", reference], owner))
    first = page("visible_page_one", "Rows", "rank", 1)
    boundary = first["_pageInfo"]["endCursor"]
    if boundary:
        page("visible_page_two_even_if_no_next", "Rows", "rank", 1, boundary)
    page("visible_page_size_two", "Rows", "rank", 2)
    page("visible_wide_page", "Rows", "rank", 4)
    page("visible_page_one_repeat", "Rows", "rank", 1)
    query("ties_unlimited", "{Ties(order:{rank:ASC}){_docID name rank}}")
    token = None
    for n in range(5):
        rows = page(f"ties_{n+1}", "Ties", "rank", 1, token)
        if not rows["_pageInfo"]["hasNext"]:
            break
        token = rows["_pageInfo"]["endCursor"]
    # Adjacent binary64 values at 0.5. The gap is half an absolute f64 EPSILON.
    values = ["0.5", "0.5000000000000001", "0.5000000000000002"]
    for name, value in zip("xyz", values):
        query("setup_float_" + name,
              f'mutation{{add_Numbers(input:{{name:"{name}",value:{value}}}){{_docID name value}}}}')
    for phase in ("before", "after"):
        if phase == "after":
            cli(["index", "new", "--collection", "Numbers", "--fields", "value"])
        for name, value in zip("xyz", values):
            expr = f"{{Numbers(filter:{{value:{{_eq:{value}}}}}){{_docID name value}}}}"
            query(f"float_{phase}_{name}", expr)
            if name == "y":
                query(f"float_explain_{phase}", "query @explain(type:execute)" + expr)
        query("float_all_" + phase, "{Numbers{_docID name value}}")


records["version"] = json.loads(subprocess.check_output([binary, "version", "--format", "json"]))
with tempfile.TemporaryDirectory(prefix="vive-cursor-probe-") as root:
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    endpoint = f"127.0.0.1:{port}"
    with open(Path(root) / "node.log", "w+") as log:
        node = subprocess.Popen(
            [binary, "start", "--rootdir", root, "--url", endpoint, "--store", "memory",
             "--no-p2p", "--no-keyring", "--workers", "1", "--document-acp-type", "local",
             "--log-level", "error", "--no-log-color"], stdout=log, stderr=subprocess.STDOUT,
        )
        try:
            for _ in range(120):
                if node.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(log.read())
                try:
                    with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                        break
                except OSError:
                    time.sleep(0.05)
            else:
                raise RuntimeError("startup timeout")
            run_probe()
        finally:
            node.terminate()
            try:
                node.wait(timeout=8)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()
            records["node_exit"] = node.returncode
            Path("cursor-results.json").write_text(json.dumps(records, indent=2) + "\n")
