"""Blocked loopback measurements with an allocation-free native client."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import ctypes as C
import gzip
from itertools import permutations
import json
import math
import os
from pathlib import Path
import random
import socket
from statistics import median
import struct
import subprocess
import threading

from correctness import GET, PUT, REPLY, connect, exchange, expect, record, request, service, stop

HERE = Path(__file__).resolve().parent


class Sample(C.Structure):
    _fields_ = [("request", C.c_char_p), ("response", C.c_void_p),
                ("request_size", C.c_size_t), ("response_size", C.c_size_t),
                ("start", C.c_uint64), ("end", C.c_uint64)]


def native_client(cc, work):
    so = work / "client.so"
    subprocess.run([cc, "-O3", "-fPIC", "-shared", HERE/"client.c", "-o", so], check=True)
    run = C.CDLL(str(so)).kv_batch
    run.argtypes = [C.c_int, C.POINTER(Sample), C.c_size_t]
    return run


class Trace:
    def __init__(self, rows, workload, count, rng):
        self.initial = rows
        keys = list(rows)
        self.requests = []
        self.samples = (Sample * count)()
        size = len(rows[keys[0]][1])
        self.storage = C.create_string_buffer((12 + size) * count)
        ptr = C.addressof(self.storage)
        for i in range(count):
            key = rng.choice(keys)
            update = workload == "put" or (workload == "mixed" and i % 8 == 0)
            value = rng.randbytes(size) if update else None
            req = request(PUT, key, value) if update else request(GET, key)
            self.requests.append((key, value, req))
            n = 12 if update else 12 + size
            self.samples[i] = Sample(req, ptr, len(req), n)
            ptr += n

    def verify(self):
        state = dict(self.initial)
        writes, times, revisions = [], [], []
        for (key, value, req), s in zip(self.requests, self.samples):
            reply = C.string_at(s.response, s.response_size)
            status, size, rev = REPLY.unpack_from(reply)
            expect((status, size), (0, len(reply)-12))
            if value is not None:
                expect(size, 0)
                if writes and rev <= writes[-1][0]:
                    raise AssertionError("out-of-order acknowledgments")
                state[key] = rev, value
                writes.append((rev, req))
            else:
                expect((rev, reply[12:]), state[key])
            times.append(s.end-s.start)
            revisions.append(rev)
        return writes, dict(start_ns=self.samples[0].start, end_ns=self.samples[-1].end,
                            latency_ns=times, revisions=revisions)


def recipe(args, workload, workers, block):
    rng = random.Random(args.seed+block)
    entries = [(f"key-水-{i:08d}".encode(), (i+1, rng.randbytes(args.bytes)))
               for i in range(args.keys)]
    initial = b"".join(record(request(PUT, key, value)) for key, (_, value) in entries)
    count = getattr(args, workload)
    clients = [Trace(dict(entries[i::workers]), workload, count, rng) for i in range(workers)]
    return initial, clients


def trial(binary, path, launcher, run, initial, traces):
    path.write_bytes(initial)
    workers = len(traces)
    start = threading.Barrier(workers)

    def client(sock, trace):
        start.wait(timeout=30)
        rc = run(sock.fileno(), trace.samples, len(trace.samples))
        if rc:
            raise OSError(rc, os.strerror(rc))

    with service(binary, path, workers, launcher) as (proc, port, startup_ns), ExitStack() as stack:
        sockets = []
        for t in traces:
            sock = stack.enter_context(connect(port))
            for key, (rev, payload) in t.initial.items():
                expect(exchange(sock, request(GET, key)), (0, rev, payload))
            sock.setblocking(True)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, struct.pack("ll", 30, 0))
            sockets.append(sock)
        with ThreadPoolExecutor(workers) as pool:
            list(pool.map(client, sockets, traces))
        shutdown_ns = stop(proc, sockets[0])
        peak = launcher.peak_bytes()
    clients, writes = [], []
    for trace in traces:
        mutations, observation = trace.verify()
        clients.append(observation)
        writes.extend(mutations)
    writes.sort()
    first = sum(len(c.initial) for c in traces) + 1
    expect([rev for rev, _ in writes], list(range(first, first+len(writes))))
    expect(path.read_bytes(), initial + b"".join(record(pkt) for _, pkt in writes))
    elapsed = max(c["end_ns"] for c in clients) - min(c["start_ns"] for c in clients)
    durations = sorted(t for c in clients for t in c["latency_ns"])
    return dict(startup_ns=startup_ns, shutdown_ns=shutdown_ns, peak_rss_bytes=peak, elapsed_ns=elapsed,
                requests=len(durations), commits=len(writes), ops_per_second=len(durations)*1e9/elapsed,
                p50_ns=median(durations), p95_ns=durations[math.ceil(0.95*len(durations))-1],
                clients=clients)


def measure(args, products, work, launcher):
    run = native_client(args.cc, work)
    orders = list(permutations(products))
    rows = []
    with gzip.open(args.out / "samples.jsonl.gz", "wt") as log:
        for block in range(args.blocks):
            for workload in args.workloads:
                for workers in args.workers:
                    initial, traces = recipe(args, workload, workers, block)
                    for arm in orders[block % len(orders)]:
                        row = dict(block=block, workload=workload, workers=workers, arm=arm)
                        row.update(trial(products[arm], work / "timing", launcher, run, initial, traces))
                        log.write(json.dumps(row, separators=(",", ":"))+"\n")
                        del row["clients"]
                        rows.append(row)
            print(f"Measured block {block+1}/{args.blocks}", flush=True)
    groups = {}
    for row in rows:
        key = row["workload"], row["workers"], row["arm"]
        groups.setdefault(key, []).append(row)
    summary = []
    fields = ("p50_ns", "p95_ns", "ops_per_second", "peak_rss_bytes", "startup_ns", "shutdown_ns")
    for (workload, workers, arm), trials in sorted(groups.items()):
        row = dict(arm=arm, workload=workload, workers=workers)
        row.update({k: median(t[k] for t in trials) for k in fields})
        summary.append(row)
    return dict(blocks=rows, medians=summary)
