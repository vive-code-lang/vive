"""Compare ordered demux, decode and mux header events in configured FFmpeg builds."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.registered_client import link_client


def compare(programs, work, inputs):
    events = packets = total = 0
    for sample in inputs:
        receipts = []
        for exe in programs:
            out = work / (exe.parent.name + '.mp3')
            trace = subprocess.check_output([exe, sample, out])
            receipts.append((trace, out.read_bytes()))
        if receipts[0] != receipts[1]:
            raise SystemExit(f"{sample}: packet, frame, ordered log or MP3 bytes differ")
        trace, data = receipts[0]
        events += sum(row.startswith(b'layer') for row in trace.splitlines())
        packets += sum(row.startswith(b'packet ') for row in trace.splitlines())
        total += len(data)
    print(f"{len(inputs)} streams, {packets} packets, {events} ordered header events, {total} mux bytes")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for flag in ('stock', 'checked', 'work'):
        p.add_argument('--' + flag, required=True, type=Path)
    p.add_argument('samples', nargs='+', type=Path)
    a = p.parse_args()
    programs = []
    for mode, build in (('stock', a.stock), ('checked', a.checked)):
        dest = (a.work / mode).resolve()
        dest.mkdir(parents=True, exist_ok=True)
        programs.append(link_client(build.resolve(), HERE / 'media_trace.c', dest / 'trace'))
    compare(programs, a.work, a.samples)
