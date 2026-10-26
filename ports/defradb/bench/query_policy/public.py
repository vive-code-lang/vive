"""Prepare, validate, then measure the finite public query-policy workload.

No compiler is invoked. Validation and accepted-seek diagnostics use copies that
are never timed. See PUBLIC_DESIGN.md in the accompanying work packet.
"""

import argparse
import base64
from contextlib import contextmanager
from datetime import datetime, timezone
import http.client
import itertools
import json
import os
from pathlib import Path
import random
import shutil
import socket
import subprocess
import time


ARMS = ("original", "scalar", "native")
SIZES = {"Empty": 0, "One": 1, "Rows": 4096, "Bounds": 4097}
FIELDS = "_docID rank payload"
START_OPTIONS = [
    "--store", "regolith", "--no-p2p", "--no-keyring", "--workers", "2",
    "--document-acp-type", "none", "--no-telemetry", "--log-level", "error",
    "--no-signing", "--no-encryption", "--no-searchable-encryption",
]
SERVER_ENV = {"RUST_LOG": "error"}


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def load(path):
    return json.loads(path.read_text())


def same_json(left, right):
    options = {"sort_keys": True, "separators": (",", ":"), "ensure_ascii": False,
               "allow_nan": False}
    return json.dumps(left, **options) == json.dumps(right, **options)


def cpu_ticks(pid):
    # comm can contain spaces and parentheses; the remaining fields start at 3.
    fields = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
    return int(fields[11]) + int(fields[12])


def cpu_list(value):
    cpus = set()
    try:
        for part in value.split(","):
            bounds = [int(item) for item in part.split("-")]
            if len(bounds) == 1:
                cpus.add(bounds[0])
            elif len(bounds) == 2 and bounds[0] <= bounds[1]:
                cpus.update(range(bounds[0], bounds[1] + 1))
            else:
                raise ValueError(value)
        if not cpus or min(cpus) < 0:
            raise ValueError(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError("Expected CPU numbers or ranges, such as 64-67,70") from error
    return sorted(cpus)


@contextmanager
def server(binary, store, evidence, timeout, server_cpus=None):
    evidence.mkdir(parents=True, exist_ok=True)
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    command = [str(binary), "start", "--rootdir", str(store),
               "--url", f"127.0.0.1:{port}", *START_OPTIONS]
    if server_cpus is not None:
        command = ["taskset", "--cpu-list", ",".join(map(str, server_cpus)), *command]
    receipt = {"command": command, "cwd": str(evidence), "readiness": "TCP connect only",
               "environment_overrides": SERVER_ENV,
               "requested_cpu_mask": server_cpus}
    with (evidence / "server.log").open("wb") as log:
        receipt["launch_utc"] = datetime.now(timezone.utc).isoformat()
        receipt["launch_monotonic_ns"] = time.monotonic_ns()
        process = subprocess.Popen(command, cwd=evidence, stdout=log, stderr=subprocess.STDOUT,
                                   env={**os.environ, **SERVER_ENV})
        receipt["pid"] = process.pid
        save(evidence / "server.json", receipt)
        try:
            deadline = time.monotonic() + timeout
            while True:
                if process.poll() is not None:
                    raise RuntimeError(f"Server exited during startup; see {evidence / 'server.log'}")
                try:
                    with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                        break
                except OSError:
                    if time.monotonic() >= deadline:
                        raise TimeoutError("Server did not open its listening socket")
                    time.sleep(0.05)
            receipt["ready_monotonic_ns"] = time.monotonic_ns()
            receipt["ready_utc"] = datetime.now(timezone.utc).isoformat()
            connection = http.client.HTTPConnection("127.0.0.1", port, timeout=timeout)
            receipt["effective_cpu_mask"] = sorted(os.sched_getaffinity(process.pid))
            save(evidence / "server.json", receipt)
            if server_cpus is not None and receipt["effective_cpu_mask"] != server_cpus:
                raise RuntimeError("Server did not receive the requested CPU mask")
            try:
                yield process, connection
            finally:
                connection.close()
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
                    receipt["forced_kill"] = True
            receipt["finish_monotonic_ns"] = time.monotonic_ns()
            receipt["finish_utc"] = datetime.now(timezone.utc).isoformat()
            receipt["exit"] = process.returncode
            save(evidence / "server.json", receipt)
    if process.returncode != 0:
        raise RuntimeError(f"Server exited with {process.returncode}; see {evidence / 'server.log'}")


def request(connection, path, payload, *, text=False):
    data = payload.encode() if text else json.dumps(payload, separators=(",", ":")).encode()
    mime = "text/plain" if text else "application/json"
    start = time.perf_counter_ns()
    connection.request("POST", "/api/v0/" + path, data, {"Content-Type": mime})
    address = {"local": connection.sock.getsockname(), "peer": connection.sock.getpeername()}
    response = connection.getresponse()
    raw = response.read()
    try:
        body = json.loads(raw) if raw else None
    except ValueError as error:
        raise RuntimeError(f"Non-JSON HTTP {response.status}: {raw!r}") from error
    elapsed = time.perf_counter_ns() - start
    if response.status != 200:
        raise RuntimeError(f"HTTP {response.status}: {body!r}")
    return body, elapsed, len(raw), address


def query(connection, source):
    body, wall, size, address = request(connection, "graphql", {"query": source})
    if body.get("errors"):
        raise RuntimeError(f"GraphQL errors: {body['errors']!r}")
    return body["data"], wall, size, address


def token(row, keyed=True):
    payload = {"d": row["_docID"]}
    if keyed:
        payload["k"] = {"rank": row["rank"]}
    payload["o"] = ""
    encoded = json.dumps(payload, separators=(",", ":"), ensure_ascii=False).encode()
    return base64.urlsafe_b64encode(encoded).decode().rstrip("=")


def fixture_payload(collection, rank):
    return f"{collection}:{rank:08d}".ljust(64, "x")


def prepare(args):
    fixture = args.work / "fixture"
    fixture.mkdir(parents=True)  # Never overwrite a previous fixture.
    rows = {}
    with server(args.original, fixture, args.work / "prepare", args.timeout,
                args.server_cpus) as (_, connection):
        schema = " ".join(f"type {name} {{ rank: Int payload: String }}" for name in SIZES)
        definitions, _, _, _ = request(connection, "collections", schema, text=True)
        save(args.work / "prepare/collections.json", definitions)
        for name, size in SIZES.items():
            rows[name] = []
            for start in range(0, size, 128):
                values = ",".join(
                    "{rank:%d,payload:%s}" % (rank, json.dumps(fixture_payload(name, rank)))
                    for rank in range(start, min(size, start + 128))
                )
                source = f"mutation {{ add_{name}(input:[{values}]) {{ {FIELDS} }} }}"
                result, _, _, _ = query(connection, source)
                added = sorted(result[f"add_{name}"], key=lambda row: row["rank"])
                for rank, row in zip(range(start, min(size, start + 128)), added, strict=True):
                    expected = {"_docID": row["_docID"], "rank": rank,
                                "payload": fixture_payload(name, rank)}
                    if not same_json(row, expected) or not isinstance(row["_docID"], str) or not row["_docID"]:
                        raise AssertionError((name, rank, row))
                rows[name].extend(added)
            if len({row["_docID"] for row in rows[name]}) != size:
                raise AssertionError(f"Duplicate or missing IDs in {name}")
            index, _, _, _ = request(connection, "index", {
                "name": f"{name}_rank", "collection": name, "fields": ["rank"],
            })
            save(args.work / f"prepare/index-{name}.json", index)
    save(args.work / "fixture.json", {
        "rust_revision": "76e33a06a85d4e5108a59f2aac92070df70e51de",
        "creator": str(args.original), "start_options": START_OPTIONS,
        "collections": rows, "payload_bytes": 64,
        "status": "Prepared and closed; no measurement has run",
    })


def cases_for(rows):
    cases = []

    def limited(name, collection, arguments, selected):
        cases.append({"name": name, "collection": collection, "seek": None,
                      "ordering": "payload ASC",
                      "workload_scope": "Full scan and OrderBy; optional outer LimitNode",
                      "query": f"{{ page: {collection}(order:{{payload:ASC}}{arguments}) {{ {FIELDS} }} }}",
                      "expected": {"page": selected}})

    def backward(name, collection, last, selected, has_prev, boundary=None, keyed=True):
        before = token(rows[collection][boundary], keyed) if boundary is not None else None
        arguments = f",last:{last}" + (",before:" + json.dumps(before) if before else "")
        info = {"hasNext": boundary is not None, "hasPrev": has_prev,
                "startCursor": token(selected[0]) if selected else None,
                "endCursor": token(selected[-1]) if selected else None}
        cases.append({"name": name, "collection": collection,
                      "seek": boundary is not None and keyed, "boundary_rank": boundary,
                      "before": before,
                      "query": f"{{ _cursor {{ {collection}(order:{{rank:ASC}}{arguments}) {{ {FIELDS} }} "
                               "_pageInfo { hasNext hasPrev startCursor endCursor } } }",
                      "expected": {"_cursor": {collection: selected, "_pageInfo": info}}})

    limited("empty_limit", "Empty", ",limit:64", [])
    limited("public_zero_unlimited", "Rows", ",limit:0", rows["Rows"])
    limited("single_limit", "One", ",limit:1", rows["One"])
    limited("offset_page", "Rows", ",offset:2048,limit:64", rows["Rows"][2048:2112])
    limited("exhausted_offset", "Rows", ",offset:4097,limit:64", [])
    limited("full_4096", "Rows", "", rows["Rows"])
    backward("empty_keyed_backward", "Bounds", 64, [], False, 0)
    backward("single_keyed_backward", "Bounds", 1, rows["Bounds"][:1], False, 1)
    backward("keyed_before_4096", "Bounds", 64, rows["Bounds"][4032:4096], True, 4096)
    backward("legacy_before_4096", "Bounds", 64, rows["Bounds"][4032:4096], True, 4096, False)
    backward("no_token_backward", "Rows", 64, rows["Rows"][4032:], True)
    backward("legacy_before_2048", "Rows", 64, rows["Rows"][1984:2048], True, 2048, False)
    return cases


def check(actual, case, evidence):
    if not same_json(actual, case["expected"]):
        save(evidence, {"case": case["name"], "actual": actual, "expected": case["expected"]})
        raise AssertionError(f"Unexpected rows/page information: {evidence}")


def clone_fixture(work, destination):
    shutil.copytree(work / "fixture", destination)


def validate(args, binaries):
    fixture = load(args.work / "fixture.json")
    cases = cases_for(fixture["collections"])
    validation = args.work / "validation"
    validation.mkdir()
    save(args.work / "cases.json", cases)
    diagnostics = []
    for arm, binary in binaries.items():
        evidence = validation / arm
        store = evidence / "store"
        clone_fixture(args.work, store)
        with server(binary, store, evidence, args.timeout, args.server_cpus) as (_, connection):
            # Generate and inspect tokens on validation copies, never timed servers.
            for collection, rank in (("Bounds", 0), ("Bounds", 1), ("Bounds", 4096), ("Rows", 2048)):
                source = (f"{{ _cursor {{ {collection}(filter:{{rank:{{_eq:{rank}}}}},"
                          f"order:{{rank:ASC}},first:1) {{ {FIELDS} }} "
                          "_pageInfo { hasNext hasPrev startCursor endCursor } } }")
                actual, _, _, _ = query(connection, source)
                row = fixture["collections"][collection][rank]
                page = actual["_cursor"]
                if (not same_json(page[collection], [row])
                        or not same_json(page["_pageInfo"]["startCursor"], token(row))):
                    raise AssertionError((collection, rank, actual))
                save(evidence / f"token-{collection}-{rank}.json", {"query": source, "actual": actual})
            for case in cases:
                actual, _, _, _ = query(connection, case["query"])
                check(actual, case, evidence / f"failure-{case['name']}.json")
                explain = {}
                for kind in ("simple", "execute"):
                    explained, _, _, _ = query(connection, f"query @explain(type:{kind}) " + case["query"])
                    explain[kind] = explained
                save(evidence / f"{case['name']}.json", {"query": case["query"], "actual": actual,
                                                        "explain": explain})
                if case["seek"] is not None:
                    diagnostics.append({"arm": arm, "case": case["name"], "query": case["query"],
                                        "expected_accepted_seek": case["seek"]})
        shutil.rmtree(store)
    save(args.work / "seek-required.json", {
        "note": "Supply actual accepted-seek observations from separate diagnostic processes/builds. "
                "Index names and index fetch counts alone do not establish accepted seek.",
        "observations_required": diagnostics,
    })
    save(args.work / "validated.json", {"binaries": {k: str(v) for k, v in binaries.items()},
                                        "cases": len(cases), "arms": list(binaries),
                                        "status": "Rows/tokens/page fields matched; accepted-seek evidence still separate"})


def require_seek_proof(args, binaries, cases):
    proof = load(args.seek_proof)
    actual = {(item["arm"], item["case"]): item for item in proof["observations"]}
    for arm, binary in binaries.items():
        for case in cases:
            if case["seek"] is None:
                continue
            item = actual[(arm, case["name"])]
            if (item["accepted_seek"] is not case["seek"] or item["query"] != case["query"]
                    or item["timing_binary"] != str(binary)):
                raise ValueError(f"Mismatched accepted-seek evidence for {arm}/{case['name']}")
            artifact = Path(item["evidence"])
            if not artifact.is_absolute():
                artifact = args.seek_proof.parent / artifact
            if not artifact.is_file():
                raise FileNotFoundError(artifact)
    return proof


def phase(connection, process, case, count, evidence):
    # The batch interval includes HTTP, response reads and JSON decoding. Expected
    # result comparisons and disk writes happen only after both timing snapshots.
    ticks_before = cpu_ticks(process.pid)
    utc_before_start = datetime.now(timezone.utc).isoformat()
    start = time.perf_counter_ns()
    completed = []
    try:
        for _ in range(count):
            completed.append(query(connection, case["query"]))
    except Exception as error:
        end = time.perf_counter_ns()
        utc_after_end = datetime.now(timezone.utc).isoformat()
        wall = end - start
        ticks_after = cpu_ticks(process.pid) if process.poll() is None else None
        save(evidence, {"error": repr(error), "attempted": len(completed) + 1,
                        "completed_transport": len(completed), "wall_ns": wall,
                        "perf_counter_start_ns": start, "perf_counter_end_ns": end,
                        "utc_before_start": utc_before_start, "utc_after_end": utc_after_end,
                        "server_cpu_ticks": None if ticks_after is None else ticks_after - ticks_before})
        raise
    end = time.perf_counter_ns()
    utc_after_end = datetime.now(timezone.utc).isoformat()
    wall = end - start
    ticks_after = cpu_ticks(process.pid)
    result = {"attempted": count, "completed_transport": count, "batch_wall_ns": wall,
              "perf_counter_start_ns": start, "perf_counter_end_ns": end,
              "utc_before_start": utc_before_start, "utc_after_end": utc_after_end,
              "request_wall_ns": [item[1] for item in completed],
              "response_bytes": [item[2] for item in completed],
              "client_socket_addresses": [item[3] for item in completed],
              "server_cpu_ticks": ticks_after - ticks_before,
              "server_cpu_seconds": (ticks_after - ticks_before) / os.sysconf("SC_CLK_TCK")}
    for index, (actual, _, _, _) in enumerate(completed):
        if not same_json(actual, case["expected"]):
            save(evidence, {**result, "exact_results_checked": index,
                            "actual": actual, "expected": case["expected"]})
            raise AssertionError(f"Unexpected rows/page information: {evidence}")
    return {**result, "completed": count, "exact_results_checked": count}


def measure(args, binaries, plan=None):
    validated = load(args.work / "validated.json")
    if validated["binaries"] != {k: str(v) for k, v in binaries.items()}:
        raise ValueError("Validate these exact supplied binary paths before measurement")
    cases = load(args.work / "cases.json")
    proof = require_seek_proof(args, binaries, cases)
    measured = args.work / "measured"
    measured.mkdir()
    save(measured / "seek-proof.json", proof)
    if plan is None:
        rng = random.Random(args.seed)
        plan = []
        for case in cases:
            orders = list(itertools.permutations(ARMS)) * 4
            rng.shuffle(orders)
            plan.extend({"case": case["name"], "block": block, "order": order}
                        for block, order in enumerate(orders))
        rng.shuffle(plan)
    blocks_per_case = len({group["block"] for group in plan})
    save(measured / "plan.json", {"seed": args.seed, "blocks_per_case": blocks_per_case, "groups": plan})
    save(measured / "protocol.json", {
        "blocks": blocks_per_case, "seed": args.seed, "plan": str(measured / "plan.json"),
        "warmups": 3, "repeated_requests": 64, "start_options": START_OPTIONS,
        "server_environment_overrides": SERVER_ENV,
        "binaries": {k: str(v) for k, v in binaries.items()},
        "cpu_ticks_per_second": os.sysconf("SC_CLK_TCK"),
        "clock_observations": "UTC stamps are adjacent to monotonic/perf-counter endpoints; "
                              "no cross-clock synchronization is asserted",
        "connection_policy": "One reusable HTTPConnection per fresh server; first request includes connect",
        "cache_policy": "No OS cache flush; same prebuilt fixture copied for each arm/case/block",
        "ordinary_query_scope": "Unindexed payload ASC includes full scan and OrderBy; "
                                "pinned rank-indexed zero-limit/double-offset defects remain untimed controls",
        "server_requested_cpu_mask": args.server_cpus,
        "client_requested_cpu": args.client_cpu,
        "client_effective_cpu_mask": sorted(os.sched_getaffinity(0)),
        "invocation": args.invocation, "cwd": str(Path.cwd()),
        "build_provenance": load(args.build_provenance) if args.build_provenance else None,
    })
    by_name = {case["name"]: case for case in cases}
    with (measured / "samples.jsonl").open("x") as output:
        for group in plan:
            case = by_name[group["case"]]
            block, order = group["block"], group["order"]
            for position, arm in enumerate(order):
                evidence = measured / case["name"] / f"block-{block:02d}" / arm
                store = evidence / "store"
                evidence.mkdir(parents=True)
                record = {"case": case["name"], "block": block, "arm": arm,
                          "arm_order": order, "position": position, "query": case["query"]}
                try:
                    clone_fixture(args.work, store)
                    with server(binaries[arm], store, evidence, args.timeout,
                                args.server_cpus) as (process, connection):
                        record["pid"] = process.pid
                        record["server_effective_cpu_mask"] = sorted(os.sched_getaffinity(process.pid))
                        record["first"] = phase(connection, process, case, 1, evidence / "first-failure.json")
                        # Warmup response validation is intentionally outside all measured intervals.
                        record["warmups_completed"] = 0
                        for index in range(3):
                            actual, _, _, _ = query(connection, case["query"])
                            check(actual, case, evidence / f"warmup-{index}-failure.json")
                            record["warmups_completed"] += 1
                        record["repeated"] = phase(connection, process, case, 64,
                                                   evidence / "repeated-failure.json")
                    record["status"] = "ok"
                except Exception as error:
                    record["status"] = "failed"
                    record["error"] = repr(error)
                    save(evidence / "sample.json", record)
                    output.write(json.dumps(record) + "\n")
                    output.flush()
                    raise
                save(evidence / "sample.json", record)
                output.write(json.dumps(record) + "\n")
                output.flush()
                shutil.rmtree(store)


def main():
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "validate", "measure"))
    parser.add_argument("work", type=Path)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--scalar", type=Path)
    parser.add_argument("--native", type=Path)
    parser.add_argument("--seek-proof", type=Path)
    parser.add_argument("--build-provenance", type=Path)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--seed", type=int, default=20261026)
    parser.add_argument("--server-cpus", type=cpu_list)
    parser.add_argument("--client-cpu", type=int)
    args = parser.parse_args()
    args.invocation = [sys.executable, *sys.argv]
    args.work = args.work.resolve()
    if args.client_cpu is not None:
        os.sched_setaffinity(0, {args.client_cpu})
    binaries = {}
    for arm in ARMS:
        path = getattr(args, arm)
        if path is None:
            if args.mode != "prepare":
                parser.error(f"--{arm} is required for {args.mode}")
            continue
        path = path.resolve()
        if not path.is_file() or not os.access(path, os.X_OK):
            parser.error(f"Not an executable file: {path}")
        binaries[arm] = path
        setattr(args, arm, path)
    if args.mode == "measure" and args.seek_proof is None:
        parser.error("--seek-proof is required for measurement")
    try:
        if args.mode == "prepare":
            prepare(args)
        elif args.mode == "validate":
            validate(args, binaries)
        else:
            measure(args, binaries)
    except Exception as error:
        save(args.work / f"{args.mode}-failure.json", {
            "invocation": args.invocation, "cwd": str(Path.cwd()), "error": repr(error),
        })
        raise


if __name__ == "__main__":
    main()
