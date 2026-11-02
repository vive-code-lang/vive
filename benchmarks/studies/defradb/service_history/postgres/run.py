#!/usr/bin/env python3
"""Measure grouped HAVING through DefraDB's PostgreSQL wire server."""
import argparse
from contextlib import contextmanager, nullcontext
import json
import os
from pathlib import Path
import random
import signal
import socket
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[4])]
from benchmarks.tokenizer import select_environment
from crossings import CONTROLS

FIELD = "metric" + "x" * 4096
GROUP = "SELECT team, COUNT(*) AS n FROM Scores GROUP BY team"
QUERIES = {
    "all": (GROUP, [("g1", 1), ("g2", 2), ("g3", 3), ("g4", 4)]),
    "simple": (GROUP + " HAVING COUNT(*) >= 3", [("g3", 3), ("g4", 4)]),
    "none": (GROUP + " HAVING COUNT(*) > 12", []),
    "and": (GROUP + " HAVING COUNT(*) >= 2 AND COUNT(*) < 4", [("g2", 2), ("g3", 3)]),
    "nested": (GROUP + " HAVING (COUNT(*) < 2 OR COUNT(*) >= 3) AND COUNT(*) != 4",
               [("g1", 1), ("g3", 3)]),
    "long": (f"SELECT team, MAX({FIELD}) AS mx FROM Scores GROUP BY team "
             f"HAVING MAX({FIELD}) > 2 AND MAX({FIELD}) <= 12",
             [("g2", 3), ("g3", 6), ("g4", 10)]),
}
COHORTS = {"frozen": ["stock", "before", "after"],
           "historical": ["stock", "previous", "selected"],
           "all": ["stock", "previous", "selected", "before", "after"]}


def port():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


@contextmanager
def server(executable, store, log, cpu):
    try:
        import psycopg2
    except ModuleNotFoundError as error:
        if error.name == "psycopg2":
            raise SystemExit("The PostgreSQL loopback client requires psycopg2. Pass --python-env /path/to/venv "
                             "or set VIVE_BENCH_POSTGRES_ENV to the environment containing it.") from error
        raise
    pg, http = port(), port()
    while http == pg:
        http = port()
    command = ["taskset", "-c", str(cpu), executable, "--rootdir", store,
               "--log-level", "info", "--no-keyring", "--url", f"127.0.0.1:{http}",
               "start", "--pg-address", f"127.0.0.1:{pg}", "--no-p2p", "--no-encryption",
               "--no-searchable-encryption", "--no-signing", "--store", "regolith"]
    with log.open("w") as output:
        process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=output,
                                   stderr=subprocess.STDOUT,
                                   env=dict(os.environ, RAYON_NUM_THREADS="1", TOKIO_WORKER_THREADS="1"))
        try:
            deadline = time.monotonic() + 60
            while True:
                if process.poll() is not None:
                    raise RuntimeError(f"{executable} exited {process.returncode}\n{log.read_text()[-2000:]}")
                try:
                    connection = psycopg2.connect(host="127.0.0.1", port=pg, user="anonymous",
                                                  dbname="defra", sslmode="disable", connect_timeout=2)
                    break
                except psycopg2.OperationalError:
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.02)
            connection.autocommit = True
            try:
                with connection.cursor() as cursor:
                    yield cursor
            finally:
                connection.close()
        finally:
            if process.poll() is None:
                process.send_signal(signal.SIGINT)
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def doc_ids(cursor):
    cursor.execute("SELECT _docID FROM Scores")
    return sorted(row[0] for row in cursor.fetchall())


def seed(cursor):
    cursor.execute(f"CREATE TABLE Scores (team TEXT, score INT, {FIELD} INT)")
    groups = [group for group in range(1, 5) for _ in range(group)]
    values = [f"('g{group}',{score},{score})" for score, group in enumerate(groups, 1)]
    cursor.execute(f"INSERT INTO Scores (team,score,{FIELD}) VALUES " + ",".join(values))
    ids = doc_ids(cursor)
    if len(ids) != 10 or len(set(ids)) != 10:
        raise ValueError(f"seeded document IDs: {ids}")
    return ids


def execute(cursor, name, measure=False):
    sql, expected = QUERIES[name]
    start = time.monotonic_ns() if measure else 0
    cursor.execute(sql)
    result = cursor.fetchall()
    elapsed = time.monotonic_ns() - start if measure else 0
    observed = sorted((str(team), int(value)) for team, value in result)
    if observed != expected:
        raise ValueError(f"{name}: {observed!r}, expected {expected!r}")
    return elapsed


def run(args, work):
    roles = args.arm or COHORTS[args.cohort]
    selected = args.query or (list(QUERIES) if args.original else ["simple", "long"])
    rounds = args.rounds if args.rounds is not None else (15 if args.original else 3)
    calls = args.calls if args.calls is not None else (24 if args.original else 4)
    cpus = sorted(os.sched_getaffinity(0))
    client = args.client_cpu if args.client_cpu is not None else cpus[0]
    host = args.server_cpu if args.server_cpu is not None else next((c for c in cpus if c != client), client)
    os.sched_setaffinity(0, {client})
    binaries = {role: args.products.resolve() / role / "defra" for role in roles}
    rng, rows, ids = random.Random(args.seed), [], {}
    for role, binary in binaries.items():
        directory = work / role
        directory.mkdir()
        with server(binary, directory / "db", directory / "seed.log", host) as cur:
            ids[role] = seed(cur)
            for name in QUERIES:
                execute(cur, name)
    for block in range(1 if args.check_only else rounds):
        order = list(roles)
        rng.shuffle(order)
        for role in order:
            directory = work / role
            with server(binaries[role], directory / "db", directory / f"block-{block}.log", host) as cur:
                if doc_ids(cur) != ids[role]:
                    raise ValueError(f"{role} lost stored documents after reopening")
                for name in QUERIES:
                    execute(cur, name)
                if args.check_only:
                    continue
                names = list(selected)
                rng.shuffle(names)
                for name in names:
                    for _ in range(2):
                        execute(cur, name)
                    wall = sum(execute(cur, name, measure=True) for _ in range(calls))
                    rows.append(dict(block=block, arm=role, query=name, calls=calls, wall_ns=wall))
    summary = {}
    for name in selected if rows else []:
        times = {role: {row["block"]: row["wall_ns"] / row["calls"] for row in rows
                        if row["query"] == name and row["arm"] == role} for role in roles}
        summary[name] = {
            "median_wall_us": {role: statistics.median(v.values()) / 1000 for role, v in times.items()},
            "paired_ratio_to_first_arm": {role: statistics.median(v[i] / times[roles[0]][i] for i in v)
                                          for role, v in times.items()},
        }
    return {"boundary": "psycopg2 cursor.execute plus fetchall over loopback PostgreSQL",
            "client_cpu": client, "server_cpu": host, "seed": args.seed,
            "arms": {k: str(v) for k, v in binaries.items()}, "field_bytes": len(FIELD),
            "stored_docs": 10, "groups": 4, "qualified_queries": list(QUERIES),
            "reopened_document_ids": ids, "measured_requests": sum(r["calls"] for r in rows),
            "rows": rows, "summary": summary}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--python-env", type=Path, default=os.getenv("VIVE_BENCH_POSTGRES_ENV"),
                   help="Python environment containing the psycopg2 PostgreSQL client")
    p.add_argument("--products", type=Path, default=Path(os.environ.get(
        "VIVE_POSTGRES_HAVING_PRODUCTS", ".research-cache/benchmarks/defradb-services/postgres/products")))
    p.add_argument("--cohort", choices=COHORTS, default="frozen")
    p.add_argument("--arm", action="append", choices=(*COHORTS["all"], *CONTROLS))
    p.add_argument("--query", action="append", choices=QUERIES)
    p.add_argument("--rounds", type=int)
    p.add_argument("--calls", type=int)
    p.add_argument("--seed", type=int, default=513628)
    p.add_argument("--client-cpu", type=int)
    p.add_argument("--server-cpu", type=int)
    p.add_argument("--original", action="store_true", help="all six original queries, 15 blocks, 24 calls")
    p.add_argument("--check-only", action="store_true", help="seed, reopen and grade each real server")
    p.add_argument("--artifacts", type=Path, help="new directory for stores, logs and report.json")
    p.add_argument("--out", type=Path, help="save the query receipt independently of the server stores")
    args = p.parse_args()
    select_environment(args.python_env)
    if (args.rounds is not None and args.rounds < 1) or (args.calls is not None and args.calls < 1):
        p.error("rounds and calls must be positive")
    if args.artifacts:
        args.artifacts.mkdir(parents=True)
    with (nullcontext(args.artifacts) if args.artifacts else tempfile.TemporaryDirectory()) as path:
        work = Path(path)
        result = json.dumps(run(args, work), indent=2) + "\n"
        (work / "report.json").write_text(result)
        if args.out:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(result)
        sys.stdout.write(result)


if __name__ == "__main__":
    main()
