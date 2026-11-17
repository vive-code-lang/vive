"""Compare streaming and zero-phase crossfeed through the registered FFmpeg filters."""
import argparse
from pathlib import Path
from random import Random
from struct import pack
from zlib import adler32
import subprocess


def audio(count, special=False):
    random = Random(3251)
    vals = [(random.uniform(-1, 1), random.uniform(-1, 1)) for _ in range(count)]
    vals[0] = (1.0, -0.0)
    result = b"".join(pack("<dd", *pair) for pair in vals)
    if special:
        result = result[:-80] + b"".join(pack("<QQ", a, b) for a, b in [
            (1, 1 << 63), (0x7ff0000000000000, 0),
            (0xfff0000000000000, 0x3ff0000000000000),
            (0x7ff8000000000017, 0x7ff8000000000000), (0, 0x7ff0000000000001)])
    return result


def render(exe, graph, data, rate, *, dest="f64le", channels=2):
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_threads", "1",
                           "-noauto_conversion_filters", "-f", "f64le",
                           "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-f", dest, "pipe:1"],
                          input=data, capture_output=True)


def check(stock, selected):
    scenarios = [
        ("stream", 44100, 553, 19, 0, "", ""),
        ("stream edges", 8000, 719, 1, 0, ":strength=1:range=0:slope=.01:level_in=.27:level_out=.83", ""),
        ("commands", 32000, 1051, 23, 0, "", "asendcmd=c='0.007 crossfeed strength 0.65;0.012 crossfeed slope 0.22',"),
        ("nonfinite", 44100, 131, 13, 0, "", ""),
        ("single-pair blocks", 44100, 383, 18, 1, "", ""),
        ("block", 48000, 1024, 64, 32, ":strength=.7:slope=1", ""),
        ("shifted PTS", 44100, 320, 9, 16, ":level_out=.77", "asetpts=PTS+17,"),
        ("timeline", 32000, 512, 13, 8, ":enable='not(between(n,2,6))'", ""),
        ("block command", 32000, 1440, 45, 32, "", "asendcmd=c='0.008 crossfeed range 0.91',"),
    ]
    rows = pairs = 0
    for name, rate, count, chunk, block, options, prefix in scenarios:
        data = audio(count, special=name == "nonfinite")
        graph = f"asetnsamples=n={chunk}:p=0,{prefix}crossfeed=block_size={block}{options}"
        for dest in ("f64le", "framecrc"):
            a, b = (render(exe, graph, data, rate, dest=dest) for exe in (stock, selected))
            for result in (a, b):
                if result.returncode:
                    raise ValueError(f"{name}: {result.stderr.decode()}")
            if a.stdout != b.stdout:
                first = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                             min(len(a.stdout), len(b.stdout)))
                raise ValueError(f"{name}/{dest}: byte {first}, lengths {len(a.stdout)} and {len(b.stdout)}")
            if dest == "f64le":
                if len(b.stdout) != len(data) or b.stdout == data:
                    raise ValueError(f"{name}: expected {count} transformed stereo pairs")
            else:
                rows += sum(line.startswith(b"0,") for line in b.stdout.splitlines())
            pairs += 1
    # The stock filter accesses a complete block even when FFmpeg supplies a
    # shorter frame. Use a real full block with explicit zero extension as
    # the oracle; verify that the port emits only the valid samples and PTS.
    for count, block in ((11, 16), (319, 16), (1, 32768)):
        data = audio(count)
        padded = data + bytes(((-count) % block) * 16)
        graph = f"asetpts=PTS+17,crossfeed=block_size={block}"
        expected = render(stock, graph, padded, 44100)
        got = render(selected, graph, data, 44100)
        if expected.returncode or got.returncode or len(got.stdout) != len(data):
            raise ValueError(f"partial frame {count}/{block}: failed or wrong size")
        if expected.stdout[:len(data)] != got.stdout:
            raise ValueError(f"partial frame {count}/{block}: differs from explicit zero extension")
        def crc_records(exe, payload):
            result = render(exe, graph, payload, 44100, dest="framecrc")
            if result.returncode:
                raise ValueError(result.stderr.decode())
            return [[int(field, 0) for field in row.split(b",")]
                    for row in result.stdout.splitlines() if row.startswith(b"0,")]
        baseline = crc_records(stock, padded)
        tail = count % block
        if tail:
            baseline[-1][3:] = [tail, tail * 16, adler32(got.stdout[-tail*16:], 0)]
        actual = crc_records(selected, data)
        if actual != baseline:
            raise ValueError(f"partial frame {count}/{block}: timestamps, lengths or checksum differ")
        pairs += 2
        rows += len(actual)
    for graph, channels in (("crossfeed", 1), ("crossfeed=slope=0", 2),
                            ("crossfeed=block_size=32769", 2)):
        a, b = (render(exe, graph, audio(17), 44100, channels=channels) for exe in (stock, selected))
        if a.returncode <= 0 or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"expected matching refusal for {graph}, channels={channels}")
    print(f"{pairs} matching PCM/FRAMECRC outputs, {rows} matching frame records, 3 refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    check(args.stock, args.selected)
