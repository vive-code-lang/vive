"""Exercise the generated host on Linux FIFOs; --before measures the old blocking build."""

import argparse
import csv
import errno
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import time

from faults import instrument, receipts


def exercise(out, work, mode, before):
    fifo = work / "fifo"
    os.mkfifo(fifo)
    input_fifo = mode.startswith("fifo_input")
    src, dst = (fifo, work / "out") if input_fifo else (work / "in", fifo)
    if input_fifo:
        dst.write_bytes(b"previous index")
    else:
        # One complete length-one frame; one header offset in the resulting index.
        src.write_bytes(struct.pack("<III", 1, 2, 1) + bytes([1, 19]))
    receiver = None
    fill = 0
    try:
        if mode in ("fifo_output_ready", "fifo_output_full"):
            receiver = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
        if mode == "fifo_output_full":
            sender = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
            try:
                while True:
                    fill += os.write(sender, b"x" * 4096)
            except BlockingIOError:
                pass
            finally:
                os.close(sender)
        log = out / "fault-traces" / (mode + ".log")
        with log.open("wb") as trace:
            fd = trace.fileno()
            env = {**os.environ, "HOST_TRACE_FD": str(fd), "HOST_FAULT": mode, "HOST_FAULT_AT": "0"}
            with subprocess.Popen([out / "host-faults", src, dst, "4", "1"], pass_fds=[fd], env=env,
                                  stdout=subprocess.PIPE) as child:
                wchan, waited_ms = "-", 0
                try:
                    if before:
                        # Inspect the real sleeping syscall before supplying its missing peer.
                        channel = Path(f"/proc/{child.pid}/wchan")
                        deadline = time.monotonic() + 3
                        while time.monotonic() < deadline and child.poll() is None:
                            wchan = channel.read_text().strip()
                            if wchan == "wait_for_partner":
                                break
                            time.sleep(0.005)
                        else:
                            raise AssertionError(f"old host did not block in FIFO open: {wchan}")
                        start = time.monotonic_ns()
                        try:
                            child.wait(timeout=0.5)
                            raise AssertionError("old host exited without its FIFO peer")
                        except subprocess.TimeoutExpired:
                            waited_ms = (time.monotonic_ns() - start) // 1_000_000
                        peer_flags = os.O_WRONLY if input_fifo else os.O_RDONLY
                        os.close(os.open(fifo, peer_flags | os.O_NONBLOCK))
                    stdout, _ = child.communicate(timeout=3)
                finally:
                    if child.poll() is None:
                        child.kill()
            status = child.returncode
        events = [line.split() for line in log.read_text().splitlines()]
        stops = [fields for event, *fields in events if event == "stop_before_open"]
        signal = mode.endswith("_term")
        assert stops == ([["1"]] if signal else [])
        counts, owners, held, io = receipts(events, False)
        expected_status = 3 if signal else (0 if mode.endswith("_ready") else 1)
        assert status == expected_status and bool(stdout) == (status == 0), (mode, status, stdout)
        if input_fifo:
            assert dst.read_bytes() == b"previous index" and counts["F"] == 1 and counts["T"] == 0
        else:
            assert counts["M"] == 5 and counts["T"] == 3
        opens = [list(map(int, fields)) for event, *fields in events if event == "open"]
        fd, flags, error = opens[-1]
        assert bool(flags & os.O_NONBLOCK) == (not before)
        if mode in ("fifo_output_alone", "fifo_output_term") and not before:
            assert fd < 0 and error == errno.ENXIO
        else:
            assert fd >= 0
        if mode == "fifo_output_full":
            assert "EAGAIN" in io and os.read(receiver, fill + 1) == b"x" * fill
        elif mode == "fifo_output_ready":
            assert os.read(receiver, 100) == struct.pack("<IIIII", 1, 0, 1, 2, 0)
        return [mode, status, int(signal), flags, errno.errorcode.get(error, "-"), wchan, waited_ms, owners, held, io]
    finally:
        if receiver is not None:
            os.close(receiver)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--before", action="store_true")
    args = parser.parse_args()
    out = args.out.resolve()
    instrument(out)
    (out / "fault-traces").mkdir(exist_ok=True)
    cases = ["fifo_input_term", "fifo_output_term"]
    if not args.before:
        cases += ["fifo_input_alone", "fifo_output_alone", "fifo_output_ready", "fifo_output_full"]
    with (out / ("fifo-before.tsv" if args.before else "fifo.tsv")).open("w") as result:
        writer = csv.writer(result, delimiter="\t", lineterminator="\n")
        writer.writerow(["case", "exit", "term_before_real_open", "fifo_flags", "open_error",
                         "wait_channel", "ms_held_before_supplied_peer", "id_receipts", "held_at_exit", "io_receipts"])
        for case in cases:
            with tempfile.TemporaryDirectory(dir=out) as temp:
                writer.writerow(exercise(out, Path(temp), case, args.before))
    print(f"{len(cases)} actual FIFO scenarios passed")
