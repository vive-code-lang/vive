"""Compare PCM, packet consumption, allocation history and retained frames on both decoder APIs."""
from collections import Counter
import subprocess

from shorten.decoder.fixtures import malformed, predictive
from shorten.fixtures import basic
from shorten.wire import pack, unpack


def run(program, packets, mode, *, rate=0, channels=0, bits=0, fault="none"):
    answer = subprocess.run([program, mode, str(rate), str(channels), str(bits), fault],
                            input=pack(packets), capture_output=True, check=True)
    trace = {key: [] for key in ("OPEN", "GROW", "ARRAY", "CALL", "SEND", "DRAIN", "CLOSE", "RELEASE")}
    diagnostics = []
    for line in answer.stderr.decode().splitlines():
        words = line.split()
        if words and words[0] in trace:
            trace[words[0]].append(tuple(map(int, words[1:])))
        elif words:
            diagnostics.append(line.split("] ", 1)[-1])
    return unpack(answer.stdout), trace, diagnostics


def pieces(data, n):
    return [data[i:i + n] for i in range(0, len(data), n)]


def check(programs, original, ldc):
    counts = Counter()

    def compare(group, packets, mode, **fields):
        old, new = (run(exe, packets, mode, **fields) for exe in programs)
        assert old == new, (group, mode, fields, [tuple(map(len, arm[0]))[:8] for arm in (old, new)],
                            old[1:] if old[1:] != new[1:] else "", new[1:] if old[1:] != new[1:] else "")
        counts[group] += 1
        return old

    for version in range(4):
        channels = (1, 2, 3, 8)[version]
        for kind, form in ((2, "wave"), (3, "aiff"), (5, "aifc")):
            variants = (basic(version, kind, channels, form=form),
                        predictive(version, channels, kind, (0, 1, 4, 7)[version], form))
            for data, pcm in variants:
                for chunk in (257, 8192):
                    packets = pieces(data, chunk)
                    for mode in ("direct", "public"):
                        frames, events, notes = compare("encoded_pcm", packets, mode)
                        assert not notes and b"".join(frames[:-2]) == pcm
                        assert frames[-2:] == [frames[0], packets[0]]
                        inputs, freed, planes, released, *_ = events["CLOSE"][0]
                        assert inputs == freed + 1 and planes == released + channels
    data = original.read_bytes()
    for chunk in (257, 1024, 8192, 65536):
        packets = pieces(data, chunk)
        for mode in ("direct", "public"):
            frames, _, notes = compare("original", packets, mode)
            assert len(b"".join(frames[:-2])) == 1586176
            assert frames[-2:] == [frames[0], packets[0]] and any("overread: 1" in x for x in notes)

    packets = pieces(basic(2, 5, 2, block=2048, blocks=5)[0], 8192)
    for mode in ("direct", "public"):
        for fault in ("stream", "growth", "slot1", "slot2", "slot3", "slot4", "slot5", "framebefore", "frameafter"):
            _, events, _ = compare("allocation", packets, mode, fault=fault)
            if fault.startswith("slot"):
                assert any(row[3] < 0 for row in events["ARRAY"])
            elif fault in ("stream", "growth"):
                assert any(not row[-1] for row in events["GROW"])
            else:
                assert any(row[2] == -12 for row in events["CALL"]) or any(row[1] == -12 for row in events["SEND"])
        # A real AVBufferRef ends a byte before the announced sample plane;
        # the byte after the physical extent is in an inaccessible page.
        _, events, _ = run(programs[1], packets, mode, fault="physical")
        assert any(row[2] == -542398533 for row in events["CALL"]) or any(row[1] == -542398533 for row in events["SEND"])
        counts["short_plane"] += 1
        for length in (0, 1, 4, 5, 69, 128, 8191, 8192, 65537):
            compare("truncated", pieces(data[:length], 1024), mode)

    for name, (wire, message) in malformed().items():
        for mode in ("direct", "public"):
            _, _, notes = compare("malformed_grammar", pieces(wire, 257), mode)
            if message:
                assert any(message in line for line in notes), (name, mode, message, notes)

    if ldc:
        for file in sorted(ldc.glob("123_*shn.sph")):
            wire = file.read_bytes()
            packets = pieces(wire[int(wire.splitlines()[1]):], 1024)
            channels = 1 if file.name.startswith("123_1") else 2
            ulaw = "ulaw" in file.name
            for mode in ("direct", "public"):
                frames, _, notes = compare("nist_sphere", packets, mode, rate=20000, channels=channels,
                                          bits=8 if ulaw else 16)
                if ulaw:
                    assert any("unknown audio type" in s for s in notes) and len(frames) == 1
                else:
                    assert not notes and len(b"".join(frames[:-2])) == 37120 * channels * 2
    return dict(counts)
