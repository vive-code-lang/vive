"""Compare the registered raw SHN demuxer's packets, positions, AVIO errors and ownership."""
from collections import Counter
import subprocess

from shorten.fixtures import basic, packed, prefix
from shorten.wire import pack, unpack


def run(program, data, mode="direct", *, raw=-1, chunk=73, seek=1, limit=12, fault="none"):
    answer = subprocess.run([program, mode, str(raw), str(chunk), str(seek), str(limit), fault],
                            input=pack([data]), capture_output=True, check=True)
    trace = {}
    for line in answer.stderr.decode().splitlines():
        kind, *numbers = line.split()
        trace.setdefault(kind, []).append(tuple(map(int, numbers)))
    return unpack(answer.stdout), trace


def check(programs, original):
    counts = Counter()
    media = original.read_bytes()

    def compare(group, data, mode="direct", **options):
        old, new = (run(exe, data, mode, **options) for exe in programs)
        assert old == new, (group, mode, options, old[1], new[1])
        counts[group] += 1
        return old

    for version in range(4):
        for channels in (1, 2, 8):
            data, _ = basic(version=version, ch=channels, block=23)
            for mode in ("direct", "public"):
                for raw, chunk, seek in ((-1, 29, 0), (1, 47, 1), (257, 17, 1), (4096, 4095, 0)):
                    packets, events = compare("reads", data, mode, raw=raw, chunk=chunk, seek=seek)
                    payload = b"".join(packets[:-1])
                    assert packets[-1] == packets[0] and payload == data[:len(payload)]
                    assert events["INFO"][0][:4] == (1, 86031, 5, 0)
                    allocated, freed = events["CLOSE"][0][2:4]
                    assert allocated == freed + 1 and events["RELEASE"][0][2] == events["RELEASE"][0][3]

    for version in (0, 1, 2, 3, 255):
        for typ, channels, block in ((2,1,1), (5,8,65535), (3,2,256), (9,1,32), (2,0,32), (2,9,32), (5,2,0), (5,2,65536)):
            data = b"ajkg" + bytes([version]) + packed(prefix(version, typ, channels, block, 0, 3, None)) + bytes(128)
            _, trace = compare("probe", data, "probe")
            valid = typ in (2, 3, 5) and 1 <= channels <= 8 and (not version or 1 <= block <= 65535)
            assert trace["PROBE"] == [(51 if valid else 0,)], (version, typ, channels, block, trace)
    for n in (0, 1, 4, 5, 63, 64, 68, 69, 70, 85, 1023, 1024, 1025, 4094):
        compare("probe_prefix", media[:n], "probe")
        for mode in ("direct", "public"):
            packets, _ = compare("truncated", media[:n], mode, raw=257, chunk=29, limit=10000)
            assert b"".join(packets[:-1]) == media[:n]
    for mode in ("direct", "public"):
        for fault in ("streambefore", "streamafter", "packetbefore", "packetafter", "readbefore", "readafter", "endio"):
            packets, events = compare("allocation_or_io_error", media[:218], mode, fault=fault, chunk=53)
            if fault.startswith("stream"):
                assert events["OPEN"][0][0] == -12 and not packets
                assert events["RELEASE"][0][:2] == (int(fault == "streamafter"),) * 2
            elif mode == "direct" and fault != "endio":
                row = events["CALL"][1]
                assert row[1] == (-12 if fault.startswith("packet") else -5) and row[3] == (fault == "packetafter")
        for fault in ("time_seek", "byte_seek"):
            for seek in (0, 1):
                _, events = compare("seek", media, mode, fault=fault, chunk=1024, seek=seek)
                assert events["SEEK"][0][0] < 0
    for raw in (-1, 0, 1, 127, 257, 65535):
        packets, events = compare("packet_size", media[:137], raw=raw)
        if raw == 0:
            assert events["OPEN"][0][0] < 0 and not packets
    return dict(counts)
