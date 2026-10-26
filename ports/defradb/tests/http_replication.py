"""Compare the same GraphQL write, replication, and pagination on two DefraDB binaries."""

import argparse
from contextlib import contextmanager, nullcontext
import json
from pathlib import Path
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen


@contextmanager
def node(binary, root=None, *, document_acp="none"):
    if root is None:
        directory = tempfile.TemporaryDirectory(prefix="vive-defra-node-")
        options = ["--store", "memory", "--p2paddr", "/ip4/127.0.0.1/tcp/0"]
    else:
        directory = nullcontext(root)
        options = ["--store", "regolith", "--no-p2p"]
    with directory as root:
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        address = f"127.0.0.1:{port}"
        with (Path(root) / "node.log").open("w+") as log:
            process = subprocess.Popen([
                binary, "start", "--rootdir", root, "--url", address, *options, "--no-keyring", "--workers", "2",
                "--document-acp-type", document_acp, "--no-telemetry", "--log-level", "error",
            ], stdout=log, stderr=subprocess.STDOUT)
            try:
                deadline = time.monotonic() + 30
                while time.monotonic() < deadline:
                    if process.poll() is not None:
                        log.seek(0)
                        raise RuntimeError(f"Node exited during startup: {log.read()}")
                    try:
                        with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                            break
                    except OSError:
                        time.sleep(0.05)
                else:
                    raise TimeoutError(f"Node did not listen on {address}")
                yield f"http://{address}/api/v0/"
            finally:
                process.terminate()
                try:
                    status = process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
                    raise
                if status:
                    log.seek(0)
                    raise RuntimeError(f"Node exited with {status}: {log.read()}")


def request(node_url, path, body=None, *, tx=None, method=None):
    if isinstance(body, str):
        payload, mime = body.encode(), "text/plain"
    else:
        payload, mime = None if body is None else json.dumps(body).encode(), "application/json"
    headers = {"Content-Type": mime}
    if tx is not None:
        headers["X-DefraDB-Tx"] = str(tx)
    try:
        with urlopen(Request(node_url + path, payload, headers, method=method), timeout=10) as res:
            data = res.read()
    except HTTPError as err:
        raise RuntimeError(f"{path}: {err.code} {err.read().decode()}") from err
    return json.loads(data) if data else None


def query(node_url, source):
    body = request(node_url, "graphql", {"query": source})
    if body.get("errors"):
        raise RuntimeError(f"{source}: {body['errors']}")
    return body["data"]


def await_rows(replica, expected):
    deadline = time.monotonic() + 30
    while time.monotonic() < deadline:
        rows = query(replica, "{ Notes(order: {seq: ASC}) { _docID seq label } }")["Notes"]
        if rows == expected:
            return rows
        time.sleep(0.1)
    raise AssertionError(f"Replica returned {rows}, expected {expected}")


def probe(writer_binary, replica_binary):
    with node(writer_binary) as writer, node(replica_binary) as replica:
        for endpoint in (writer, replica):
            request(endpoint, "collections", "type Notes { seq: Int label: String }")
            request(endpoint, "p2p/collections", ["Notes"])
        addresses = request(replica, "p2p/info")
        request(writer, "p2p/replicators", {"Addresses": addresses, "Collections": ["Notes"]})

        rows = []
        for seq, label in enumerate(["plain", "é_one", "É_two"], 1):
            mutation = 'mutation { add_Notes(input: {seq: %d, label: %s}) { _docID seq label } }'
            [row] = query(writer, mutation % (seq, json.dumps(label, ensure_ascii=False)))["add_Notes"]
            assert (row["seq"], row["label"]) == (seq, label), row
            rows.append(row)
        observations = {"replicated_create": await_rows(replica, rows)}

        page = '''{ page: Notes(filter: {label: {_ilike: "é_%"}}, order: {seq: ASC},
                            offset: 1, limit: 1) { _docID seq label } }'''
        first = query(replica, page)["page"]
        assert first == [rows[2]], first
        observations["page_before_update"] = first

        mutation = 'mutation { update_Notes(docIDs: [%s], input: {label: "É_new"}) { _docID seq label } }'
        [updated] = query(writer, mutation % json.dumps(rows[0]["_docID"]))["update_Notes"]
        assert updated == {**rows[0], "label": "É_new"}, updated
        rows[0] = updated
        observations["replicated_update"] = await_rows(replica, rows)
        second = query(replica, page)["page"]
        assert second == [rows[1]], second
        observations["page_after_update"] = second
        return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", nargs="?", type=Path)
    args = parser.parse_args()
    baseline = args.baseline.resolve()
    original = probe(baseline, baseline)
    if args.candidate:
        candidate = args.candidate.resolve()
        for writer, replica in [(candidate, candidate), (baseline, candidate), (candidate, baseline)]:
            ported = probe(writer, replica)
            assert ported == original, (writer, replica, original, ported)
    print(json.dumps(original, indent=2, ensure_ascii=False))
