#!/usr/bin/env python3
"""Observe the installed Rust CLI's document-ID key worker on the duplicate-label history."""
import argparse
from collections import Counter
from contextlib import contextmanager
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent


def start():
    # The corpus sends SIGTERM to its server. Let the inferior shut down cleanly.
    pid = Path(os.environ["VIVE_KEY_TRACE"]).with_suffix(".pid")
    child = subprocess.Popen([
        "gdb", "-q", "-nx", "--batch-silent", "-iex", "set auto-load off",
        "-iex", "set debuginfod enabled off", "-ex", "handle SIGTERM nostop noprint pass",
        "-x", HERE / "trace-calls.py", "-x", HERE / "trace-worker.gdb",
        "--args", os.environ["VIVE_KEY_CLI"], *sys.argv[1:],
    ])

    def shutdown(sig, _):
        if child.poll() is None:
            if pid.exists():
                os.kill(int(pid.read_text()), sig)
            else:
                child.terminate()

    signal.signal(signal.SIGTERM, shutdown)
    return child.wait()


def trace(cli, corpus, root):
    sys.path.insert(0, str(HERE.parents[4] / "experiments"))
    from defra_duplicate_history import exercise
    from defra_rust_duplicate_label import create_index, list_index

    def run(name, wrapper=None):
        return exercise("rust", cli, corpus, root / name, wrap=wrapper,
                        create_index=create_index, list_index=list_index,
                        checkpoint=lambda store, dest: None)

    stages = []

    def wrap(server, request):
        windows = []

        @contextmanager
        def lifetime(binary, engine, store, out, processes, stage):
            log = out / f"{stage}.calls"
            os.environ.update(VIVE_KEY_CLI=str(binary), VIVE_KEY_TRACE=str(log))
            windows.clear()
            begin = time.monotonic_ns()
            with server(Path(__file__).resolve(), engine, store, out, processes, stage) as endpoint:
                windows.append(("startup", begin, time.monotonic_ns()))
                yield endpoint
                begin = time.monotonic_ns()
            windows.append(("shutdown", begin, time.monotonic_ns()))
            *hits, finish = map(json.loads, log.read_text().splitlines())
            if finish != [0, len(hits)]:
                raise RuntimeError(f"{stage} has an incomplete entry trace")
            stages.append(summarize(stage, windows, hits))

        def call(endpoint, route, body, **kw):
            operation = route
            if route == "graphql":
                text = body["query"]
                operation = next(k for k in ("@explain", "add_Entries", "update_Entries", "order", "filter")
                                 if k in text)
            begin = time.monotonic_ns()
            response = request(endpoint, route, body, **kw)
            windows.append((operation, begin, time.monotonic_ns()))
            return response

        return lifetime, call

    plain = run("plain")
    traced = run("traced", wrap)
    if traced != plain:
        raise RuntimeError("The traced history differs from the untraced run")
    return dict(index_fetches=plain[2], stages=stages)


def summarize(stage, windows, hits):
    requests = []
    paths = Counter()
    for name, begin, end in windows:
        used = [(i, a, stack) for t, i, a, stack in hits if begin <= t < end]
        requests.append(dict(operation=name, entries=len(used), short_ids=Counter(i for i, _, _ in used),
                             aliases=sum(a for _, a, _ in used)))
        if name == "filter":
            paths.update(" <- ".join(stack) for _, _, stack in used)
    return dict(stage=stage, requests=requests, filter_callers=paths,
                between_requests=len(hits) - sum(r["entries"] for r in requests))


if __name__ == "__main__":
    if sys.argv[1:2] == ["start"]:
        sys.exit(start())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("installed_cli", type=Path)
    parser.add_argument("corpus", type=Path, help="oracle directory from defra_matched_cli.py")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(trace(args.installed_cli.resolve(), args.corpus.resolve(), Path(tmp)), indent=2))
