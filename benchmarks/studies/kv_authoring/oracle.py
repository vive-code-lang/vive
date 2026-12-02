"""Observe the native service over TCP, its journal and fsync boundary."""
from concurrent.futures import ThreadPoolExecutor
import os
import select
import signal
import struct
import subprocess
import sys
import threading
import time

from ..durable_kv import correctness as kv


def cas(key, revision, value=b""):
    return kv.request(6, key, struct.pack("<Q", revision) + value)


def conditional(binary, work):
    key = "水\0".encode()
    path = work / "conditional"
    packets = [cas(key, 0, b"\x80"), kv.request(kv.PUT, b"other", b"2"), cas(key, 1)]
    with kv.service(binary, path, 4) as (proc, port, _):
        for bad in (kv.request(6), kv.request(6, key, b"x"*7), cas(b"\xff", 0)):
            with kv.connect(port) as sock:
                kv.expect(kv.exchange(sock, bad), (2, 0, b""))
                kv.closed(sock)
        with kv.connect(port) as sock:
            kv.expect(kv.exchange(sock, cas(key, 1)), (4, 0, b""))
            for rev, packet in enumerate(packets, 1):
                kv.expect(kv.exchange(sock, packet), (0, rev, b""))
            kv.expect(kv.exchange(sock, cas(key, (1 << 63) + 3)), (4, 3, b""))
            kv.expect(kv.exchange(sock, kv.request(kv.GET, key)), (0, 3, b""))
        start = threading.Barrier(4)

        def contest(i):
            with kv.connect(port) as sock:
                start.wait(timeout=30)
                packet = cas(key, 3, bytes([i]))
                return kv.exchange(sock, packet), packet

        with ThreadPoolExecutor(4) as pool:
            race = sorted(pool.map(contest, range(4)))
        kv.expect([outcome for outcome, _ in race], [(0, 4, b"")] + [(4, 4, b"")] * 3)
        packets.append(race[0][1])
        proc.kill()
        kv.expect(proc.wait(timeout=30), -signal.SIGKILL)
    committed = b"".join(map(kv.record, packets))
    kv.expect(path.read_bytes(), committed)
    return key, packets, proc.returncode


def restart(binary, work, key, packets):
    path = work / "conditional"
    committed = path.read_bytes()
    path.write_bytes(committed + kv.record(cas(key, 4))[:-1])
    with kv.service(binary, path, 1) as (proc, port, _), kv.connect(port) as sock:
        kv.expect(path.read_bytes(), committed)
        kv.expect(kv.exchange(sock, kv.request(kv.GET, key)), (0, 4, packets[3][-1:]))
        kv.expect(kv.exchange(sock, kv.request(kv.GET, b"other")), (0, 2, b"2"))
        large = b"\xff" * (65535-8)
        for rev, packet in enumerate((kv.request(kv.DELETE, key), cas(key, 0, large)), 5):
            kv.expect(kv.exchange(sock, packet), (0, rev, b""))
            packets.append(packet)
        kv.expect(kv.exchange(sock, kv.request(kv.GET, key)), (0, 6, large))
        kv.stop(proc, sock)
    kv.expect(path.read_bytes(), b"".join(map(kv.record, packets)))
    corrupt = committed + kv.record(cas(key, 3, b"stale"))
    path.write_bytes(corrupt)
    exit_code = kv.refusal(binary, path, "0", "1")
    kv.expect(path.read_bytes(), corrupt)
    return dict(commits=len(packets), impossible_history_exit=exit_code)


def sync_boundary(binary, work, probe):
    path, events, fail, hold = (work / name for name in ("journal", "events", "fail", "hold"))
    loader = "DYLD_INSERT_LIBRARIES" if sys.platform == "darwin" else "LD_PRELOAD"
    env = dict(os.environ, KV_JOURNAL=str(path), KV_EVENTS=str(events), KV_FAIL=str(fail), KV_HOLD=str(hold))
    env[loader] = str(probe)
    packet = cas(b"k", 0, b"v")
    with (kv.service(binary, path, 2, env=env) as (proc, port, _),
          kv.connect(port) as sock, kv.connect(port) as reader):
        kv.expect(events.read_text(), "FD")
        hold.touch()
        sock.sendall(packet)
        try:
            until = time.monotonic() + 30
            while events.read_text() == "FD":
                if select.select([sock], [], [], .001)[0]:
                    raise AssertionError("reply before journal fsync")
                if time.monotonic() > until:
                    raise TimeoutError("no journal fsync")
            kv.expect(events.read_text(), "FDH")
            kv.expect(path.read_bytes(), kv.record(packet))
            reader.sendall(kv.request(kv.GET, b"k"))
            if select.select([sock], [], [], .1)[0]:
                raise AssertionError("reply during journal fsync")
            early = bool(select.select([reader], [], [], 0)[0])
            if early:
                kv.expect(kv.read(reader, kv.REPLY.size), kv.REPLY.pack(1, 0, 0))
        finally:
            hold.unlink()
        kv.expect(kv.read(sock, kv.REPLY.size), kv.REPLY.pack(0, 0, 1))
        kv.expect(events.read_text(), "FDHF")
        if not early:
            status, n, revision = kv.REPLY.unpack(kv.read(reader, kv.REPLY.size))
            observed = (status, revision, kv.read(reader, n))
            if observed not in ((1, 0, b""), (0, 1, b"v")):
                raise AssertionError(f"racing read returned {observed!r}")
        kv.expect(kv.exchange(sock, packet), (4, 1, b""))
        kv.expect(events.read_text(), "FDHF")
        fail.touch()
        kv.expect(kv.exchange(sock, cas(b"k", 1)), (3, 0, b""))
        code = proc.wait(timeout=30)
        if code <= 0:
            raise AssertionError(f"expected unsuccessful exit on EIO, got {code}")
        kv.closed(reader)
        kv.expect(events.read_text(), "FDHF!")
    return dict(events=events.read_text(), error_exit=code)


def check(binary, work, probe, baseline=False):
    results = {}
    stage = "conditional"
    try:
        if not baseline:
            key, packets, crash = conditional(binary, work)
            results[stage] = dict(winner=packets[3][-1], crash_exit=crash)
            stage = "restart"
            results[stage] = restart(binary, work, key, packets)
            stage = "sync"
            results[stage] = sync_boundary(binary, work, probe)
        stage = "existing"
        results[stage] = kv.check({"candidate": binary}, work, probe)["candidate"]
    except (AssertionError, OSError, RuntimeError, EOFError, subprocess.TimeoutExpired) as exc:
        results.update(failure=stage, diagnostic=str(exc))
    return results
