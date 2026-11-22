"""Independent wire and journal oracle for the durable key-value services."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import os
import reprlib
import select
import signal
import socket
import struct
import subprocess
import sys
import threading
import time
import zlib

HOST = "127.0.0.1"
GET, PUT, DELETE, STOP = 1, 2, 3, 4
HEADER = struct.Struct("<3sBHH")
REPLY = struct.Struct("<HHQ")


def expect(actual, wanted):
    if actual != wanted:
        raise AssertionError(f"expected {reprlib.repr(wanted)}, received {reprlib.repr(actual)}")


def request(op, key=b"", value=b""):
    return HEADER.pack(b"VK\x01", op, len(key), len(value)) + key + value


def record(req):
    body = req[:8] + bytes(c ^ 255 for c in req[:8]) + req[8:]
    return body + struct.pack("<I", zlib.crc32(body))


def read(sock, n):
    data = bytearray()
    while len(data) < n:
        part = sock.recv(n - len(data))
        if not part:
            raise EOFError(f"response expected {n} bytes, received {len(data)}")
        data += part
    return bytes(data)


def exchange(sock, req):
    sock.sendall(req)
    status, size, rev = REPLY.unpack(read(sock, REPLY.size))
    return status, rev, read(sock, size)


def connect(port):
    return socket.create_connection((HOST, port), timeout=30)


@contextmanager
def service(binary, path, workers, launcher=None, env=None):
    command = [str(binary), str(path), "0", str(workers)]
    if launcher:
        command = launcher.command(command)
    start = time.perf_counter_ns()
    with subprocess.Popen(command, stdout=subprocess.PIPE, start_new_session=True, env=env) as proc:
        try:
            if not select.select([proc.stdout], [], [], 30)[0]:
                raise TimeoutError(f"{binary} did not print its port")
            line = proc.stdout.readline()
            startup_ns = time.perf_counter_ns() - start
            if not line.endswith(b"\n") or not line[:-1].isdigit():
                raise RuntimeError(f"invalid startup from {binary}: {line!r}")
            yield proc, int(line), startup_ns
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)


def stop(proc, sock):
    start = time.perf_counter_ns()
    expect(exchange(sock, request(STOP)), (0, 0, b""))
    expect(proc.wait(timeout=30), 0)
    return time.perf_counter_ns() - start


def refusal(*args):
    p = subprocess.run(args, capture_output=True, timeout=30)
    if p.returncode <= 0 or p.stdout:
        raise AssertionError((args, p.returncode, p.stdout, p.stderr))
    return p.returncode


def closed(sock):
    try:
        expect(sock.recv(1), b"")
    except ConnectionResetError:
        pass


def state_of(requests):
    state = {}
    for rev, pkt in enumerate(requests, 1):
        _, op, k, _ = HEADER.unpack_from(pkt)
        key = pkt[8:8+k]
        if op == DELETE:
            del state[key]
        else:
            state[key] = (0, rev, pkt[8+k:])
    return state


def verify_rows(sock, requests):
    live = state_of(requests)
    keys = {pkt[8:8+HEADER.unpack_from(pkt)[2]] for pkt in requests}
    for key in keys:
        expect(exchange(sock, request(GET, key)), live.get(key, (1, 0, b"")))


def concurrent(port, workers, first_revision):
    start = threading.Barrier(workers)

    def client(i):
        key = f"writer{i}".encode()
        receipts = []
        with connect(port) as sock:
            start.wait(timeout=30)
            for turn in range(8):
                value = bytes([i, turn, 255])
                for pkt in (request(PUT, b"shared", value), request(PUT, key, value), request(DELETE, key)):
                    status, rev, payload = exchange(sock, pkt)
                    expect((status, payload), (0, b""))
                    if receipts and receipts[-1][0] >= rev:
                        raise AssertionError("out-of-order acknowledgments")
                    receipts.append((rev, pkt))
                    if pkt == request(PUT, key, value):
                        expect(exchange(sock, request(GET, key)), (0, rev, value))
        return receipts

    with ThreadPoolExecutor(workers) as pool:
        receipts = sorted(item for batch in pool.map(client, range(workers)) for item in batch)
    expect([r for r, _ in receipts], list(range(first_revision, first_revision + len(receipts))))
    return [pkt for _, pkt in receipts]


def exercise(binary, path):
    key = "水\x00𝄞".encode()
    huge_key = b"k" * 65535
    huge_value = bytes(range(256)) * 255 + bytes(range(255))
    packets = [request(PUT, b""), request(PUT, huge_key, huge_value), request(PUT, key, b"one"),
               request(PUT, key, b"\xff\0two"), request(DELETE, b"")]
    bad = [request(0), request(5), request(GET, b"", b"x"), request(DELETE, b"x", b"x"),
           request(STOP, b"x"), b"X" + request(GET)[1:], b"VK\2" + request(GET)[3:]]
    bad += [request(PUT, k) for k in (b"\xff", b"\xe2\x82", b"\xed\xa0\x80", b"\xc0\xaf", b"\xf4\x90\x80\x80")]
    workers = 4
    with service(binary, path, workers) as (proc, port, _):
        lock_status = refusal(binary, path, "0", "1")
        bind_status = refusal(binary, path.with_suffix(".other"), str(port), "1")
        for pkt in bad:
            with connect(port) as sock:
                expect(exchange(sock, pkt), (2, 0, b""))
                closed(sock)
        for prefix in (packets[2][:5], packets[2][:-1]):
            with connect(port) as sock:
                sock.sendall(prefix)
                sock.shutdown(socket.SHUT_WR)
                closed(sock)
        with connect(port) as sock:
            expect(exchange(sock, request(GET, key)), (1, 0, b""))
            expect(exchange(sock, request(DELETE, key)), (1, 0, b""))
            for rev, pkt in enumerate(packets, 1):
                expect(exchange(sock, pkt), (0, rev, b""))
            verify_rows(sock, packets)
        ordered = concurrent(port, workers, len(packets)+1)
        packets.extend(ordered)
        with connect(port) as client, connect(port) as idle, connect(port) as partial:
            partial.sendall(packets[2][:-1])
            verify_rows(client, packets)
            shutdown_ns = stop(proc, client)
            closed(idle)
            closed(partial)
    expected = b"".join(map(record, packets))
    expect(path.read_bytes(), expected)
    with service(binary, path, 1) as (proc, port, _), connect(port) as sock:
        pkt = request(PUT, b"before-crash", b"ack")
        expect(exchange(sock, pkt), (0, len(packets)+1, b""))
        proc.kill()
        expect(proc.wait(timeout=30), -signal.SIGKILL)
    packets.append(pkt)
    expect(path.read_bytes(), expected + record(pkt))
    return packets, dict(lock_exit=lock_status, bind_exit=bind_status, shutdown_ns=shutdown_ns,
                         bad_requests=len(bad), concurrent_requests_by_revision=[p.hex() for p in ordered],
                         crash_exit=proc.returncode, commits=len(packets))


def recover(binary, path, journal, packets):
    path.write_bytes(journal)
    mutation = request(PUT, b"shared", b"after restart")
    with service(binary, path, 1) as (proc, port, _), connect(port) as sock:
        verify_rows(sock, packets)
        expect(exchange(sock, mutation), (0, len(packets)+1, b""))
        stop(proc, sock)
    expect(path.read_bytes(), journal + record(mutation))


def damaged(binary, path):
    first = request(PUT, b"original", b"data")
    base = record(first)
    entry = record(request(PUT, b"original", b"replacement"))
    cuts = [1, 7, 15, 16, 19, len(entry)-4, len(entry)-1]
    for cut in cuts:
        path.write_bytes(base + entry[:cut])
        with service(binary, path, 1) as (proc, port, _), connect(port) as sock:
            verify_rows(sock, [first])
            expect(path.read_bytes(), base)
            expect(exchange(sock, first), (0, 2, b""))
            stop(proc, sock)
        expect(path.read_bytes(), base * 2)
    invalid = dict(magic=b"\0"*16, complement=entry[:8]*2,
                   opcode=record(request(GET))[:16], length=record(request(DELETE, b"k", b"x"))[:16],
                   checksum=entry[:-1]+bytes([entry[-1] ^ 1]), utf8=record(request(PUT, b"\xff")),
                   missing=record(request(DELETE, b"absent")))
    exits = {}
    for name, suffix in invalid.items():
        path.write_bytes(base + suffix)
        exits[name] = refusal(binary, path, "0", "1")
        expect(path.read_bytes(), base + suffix)
    return dict(torn_offsets=cuts, corrupt_exits=exits)


def sync_failure(binary, path, probe):
    events = path.with_suffix(".events")
    fail = path.with_suffix(".fail")
    loader = "DYLD_INSERT_LIBRARIES" if sys.platform == "darwin" else "LD_PRELOAD"
    env = {**os.environ, loader: str(probe), "KV_EVENTS": str(events), "KV_FAIL": str(fail)}
    a, b = request(PUT, b"key", b"a"), request(PUT, b"key", b"b")
    with service(binary, path, 2, env=env) as (proc, port, _), connect(port) as sock, connect(port) as idle:
        expect(events.read_text(), "FD")
        expect(exchange(sock, a), (0, 1, b""))
        expect(events.read_text(), "FDF")
        expect(exchange(sock, b), (0, 2, b""))
        expect(events.read_text(), "FDFF")
        expect(exchange(sock, request(GET, b"key")), (0, 2, b"b"))
        expect(exchange(sock, request(DELETE, b"absent")), (1, 0, b""))
        fail.touch()
        expect(exchange(sock, request(DELETE, b"key")), (3, 0, b""))
        code = proc.wait(timeout=30)
        if code <= 0:
            raise AssertionError(f"injected EIO caused exit {code}")
        expect(events.read_text(), "FDFF!")
        closed(idle)
    return dict(events=events.read_text(), exit=code)


def check(products, work, probe):
    result = {}
    for producer, binary in products.items():
        path = work / f"{producer} journal"
        packets, row = exercise(binary, path)
        log = path.read_bytes()
        row["recovered_by"] = []
        for consumer, reader in products.items():
            recover(reader, work / "restart", log, packets)
            row["recovered_by"].append(consumer)
        row.update(damaged(binary, work / "damaged"))
        row["sync_failure"] = sync_failure(binary, work / (producer+"-sync"), probe)
        row["usage_exits"] = [refusal(binary, path, port, workers)
                              for port, workers in [("65536", "1"), ("0", "0"), ("x", "1")]]
        result[producer] = row
    return result
