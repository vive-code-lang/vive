"""After run.py OUT --build-only, run python3 bench/host/faults.py OUT (Linux/glibc).

F, M and T are per-run stable identities for files, allocations and children.
+ acquires, ? starts joining and - releases. I/O lists the buffer offset, requested
length and actual result. The original addresses stay in OUT/fault-traces/.
"""

import csv
import errno
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
WRAPPED = "malloc free open close read write pthread_create pthread_join vive_index".split()


def instrument(out, cc="clang"):
    # Redirect only unresolved calls in these two production objects. Keep the same
    # emitted kernel and static libc; allocations made inside libc stay outside the trace.
    subprocess.run(["ld", "-r", *("--wrap=" + name for name in WRAPPED), "host.o", "adapter.o",
                    "-o", "traced-host.o"], cwd=out, check=True)
    subprocess.run([cc, "-std=c11", "-O2", "-fno-builtin", "-pthread", "-static",
                    "-fuse-ld=bfd", "-Wl,--gc-sections,--build-id=none", HERE / "faults.c",
                    "traced-host.o", "vive.o", "-o", "host-faults"], cwd=out, check=True)


def receipts(trace, failstop):
    live = {"F": {}, "M": {}, "T": {}}
    counts = dict.fromkeys(live, 0)
    events = []
    origins, io_events = {}, []

    def acquire(kind, ident):
        assert ident not in live[kind]
        counts[kind] += 1
        label = kind + str(counts[kind])
        live[kind][ident] = label
        events.append("+" + label)

    def release(kind, ident):
        events.append("-" + live[kind].pop(ident))

    for op, *args in trace:
        if op == "open":
            fd, flags, error = map(int, args)
            if flags & os.O_WRONLY:
                assert not live["T"], "opened output with unjoined workers"
            if fd >= 0:
                acquire("F", args[0])
            else:
                events.append(f"open!{error}")
        elif op == "close":
            release("F", args[0])
            if args[1] != "0":
                events.append("close!" + args[2])
        elif op == "alloc":
            assert args[0] != "(nil)"
            acquire("M", args[0])
        elif op == "free":
            assert not live["T"], "freed storage before all acquired children were joined"
            release("M", args[0])
        elif op == "spawn":
            acquire("T", args[0])
        elif op == "joining":
            events.append("?" + live["T"][args[0]])
        elif op == "joined":
            release("T", args[0])
        elif op in ("read", "write"):
            fd, ptr, n, moved, error = map(int, args)
            label = "stdout" if fd == 1 else live["F"][args[0]]
            relative = ptr - origins.setdefault((op, label), ptr)
            actual = str(moved) if moved >= 0 else errno.errorcode[error]
            io_events.append(f"{op[0]}{label}@{relative}+{n}={actual}")
        elif op in ("oom", "create_error", "join_error", "term", "blocked", "ack"):
            events.append(op)

    held = [name for owners in live.values() for name in owners.values()]
    if failstop:
        assert "join_error" in events and live["T"] and live["M"] and not live["F"]
        assert events[-1] == "join_error"
    else:
        assert not held, held
    return counts, " ".join(events), " ".join(held) or "-", " ".join(io_events) or "-"


def exercise(out, scratch, mode, at, workers, want_rc, expected_output):
    name = mode + (f"-{at}" if at else "")
    src = scratch / ("bad" if mode == "bad_container" else "in")
    dst = scratch / (name + ".index")
    if mode == "missing_output":
        dst = scratch / "missing" / "index"
    elif mode == "full_output":
        dst = Path("/dev/full")
    logfile = out / "fault-traces" / (name + ".log")
    with logfile.open("wb") as trace_file:
        fd = trace_file.fileno()
        result = subprocess.run([out / "host-faults", src, dst, str(workers), "1"],
                                env={**os.environ, "HOST_TRACE_FD": str(fd), "HOST_FAULT": mode,
                                     "HOST_FAULT_AT": str(at)},
                                pass_fds=[fd], capture_output=True, timeout=8)
    trace = [line.split() for line in logfile.read_text().splitlines()]
    assert result.returncode == want_rc, (name, result.returncode, result.stderr, trace)
    counts, log, held, io_log = receipts(trace, mode == "join_error")
    rows = lambda op: [fields for event, *fields in trace if event == op]
    detail = ""
    if mode in ("ok", "io_retry"):
        assert dst.read_bytes() == expected_output
        assert counts == {"F": 2, "M": 5, "T": workers - 1}
    if mode == "oom":
        assert len(rows("oom")) == 1 and counts["M"] == at - 1
    if mode == "create_error":
        assert rows("create_error") == [[str(errno.EAGAIN)]] and counts["T"] == at - 1
    if mode == "close_eintr":
        assert [r for r in rows("close") if r[1] == "-1"] == [rows("close")[at - 1]]
        assert rows("close")[at - 1][2] == str(errno.EINTR)
    if mode in ("job_term", "join_term", "start_term"):
        assert rows("term") == [["0"]] and not dst.exists()
        if mode == "start_term":
            assert counts["T"] == at
        else:
            child, = rows("ack")[0]
            assert [child] in rows("spawn") and rows("index").count([child]) == 1
            detail = "child requested TERM after its only kernel call"
        if mode == "join_term":
            assert rows("blocked") and "futex" in rows("blocked")[0][0]
            assert log.index("blocked") < log.index("term") < log.index("-T1")
            detail += "; owner sampled in futex wait"
    if mode == "io_retry":
        for op in ("read", "write"):
            io = [list(map(int, fields)) for fields in rows(op) if int(fields[0]) > 2]
            a, b, c = io
            assert a[:3] == b[:3] and a[3:] == [-1, errno.EINTR] and 0 < b[3] < b[2]
            assert c == [a[0], a[1] + b[3], a[2] - b[3], a[2] - b[3], 0]
        detail = "read/write same range on EINTR; advanced exactly by short count"
    if mode == "partial_write":
        a, b = [list(map(int, fields)) for fields in rows("write")]
        assert 0 < a[3] < a[2] and b == [a[0], a[1] + a[3], a[2] - a[3], -1, errno.EIO]
        assert dst.read_bytes() == expected_output[:a[3]]
        detail = f"{a[3]} output bytes visible after EIO"
    if mode == "full_output":
        assert rows("write")[0][3:] == ["-1", str(errno.ENOSPC)]
        detail = "real /dev/full ENOSPC"
    if mode == "missing_output":
        assert rows("open")[-1][2] == str(errno.ENOENT)
        detail = "real output-open ENOENT"
    if mode == "read_error":
        assert rows("read")[0][3:] == ["-1", str(errno.EIO)]
    if mode == "join_error":
        assert rows("join_error") == [[str(errno.EINVAL)]]
        detail = "process exited with storage and children outstanding"
    jobs = rows("jobs")
    return [name, result.returncode, jobs[0][0] if jobs else "-", log, held, io_log, detail or "-"]


def run(out, cc="clang"):
    instrument(out, cc)
    (out / "fault-traces").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as directory, (out / "faults.tsv").open("w") as f:
        scratch = Path(directory)
        count = 16
        u32 = lambda n: struct.pack("<I", n)
        records = [struct.pack("<II", 2, 1) + bytes([1, i]) for i in range(count)]
        (scratch / "in").write_bytes(u32(count) + b"".join(records))
        (scratch / "bad").write_bytes(b"\x01\x00")
        expected = u32(count) + struct.pack("<IIII", 0, 1, 2, 0) * count
        cases = [("ok", 0, 4, 0), ("io_retry", 0, 4, 0), ("bad_container", 0, 4, 1),
                 ("read_error", 0, 4, 1), ("partial_write", 0, 4, 1), ("missing_output", 0, 4, 1),
                 ("full_output", 0, 4, 1), ("job_term", 0, 2, 3), ("join_term", 0, 2, 3),
                 ("join_error", 2, 4, 4)]
        cases.extend(("oom", i, 4, 1) for i in range(1, 6))
        cases.extend(("create_error", i, 4, 1) for i in range(1, 4))
        cases.extend(("start_term", i, 4, 3) for i in range(1, 4))
        cases.extend(("close_eintr", i, 4, 1) for i in (1, 2))
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["case", "exit", "index_calls", "id_receipts", "held_at_exit", "io_receipts", "observation"])
        for case in cases:
            writer.writerow(exercise(out, scratch, *case, expected))
    print(f"{len(cases)} fault scenarios passed; receipts in {out / 'faults.tsv'}")


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
