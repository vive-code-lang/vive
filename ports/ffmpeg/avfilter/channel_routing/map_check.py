"""Compare registered channelmap filters and independently verify each output channel."""
import argparse
from pathlib import Path
import struct
import subprocess


def samples(sample, channel):
    return (((sample * 11 + channel * 7) % 127) - 63) * 256


def payload(channels, count=35):
    return b"".join(struct.pack("<h", samples(sample, channel))
                    for sample in range(count) for channel in channels)


def render(exe, layout, planar, mapping, dest, data):
    graph = f"aformat=sample_fmts={planar},asetnsamples=n=8:p=0,channelmap"
    if mapping:
        graph += "=" + mapping
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_threads", "1",
                           "-f", "s16le", "-ar", "48000", "-ch_layout", layout,
                           "-i", "pipe:0", "-af", graph, "-c:a", "pcm_s16le",
                           "-f", dest, "pipe:1"], input=data, capture_output=True)


def check(stock, candidate):
    cases = (
        ("stereo", 2, "1|0", (1, 0)),
        ("stereo", 2, "FR|FL|FR", (1, 0, 1)),
        ("stereo", 2, "0-2|1-0|0-1", (1, 0, 0)),
        ("stereo", 2, "1-FL|0-FR", (1, 0)),
        ("stereo", 2, "FR-1|FL-0", (0, 1)),
        ("stereo", 2, "FR-FL|FL-FR|", (1, 0)),
        ("stereo", 2, "0|+1|", (0, 1)),
        ("stereo", 2, "channel_layout=mono", (0,)),
        ("stereo", 2, "|".join(("1", "0") * 5), (1, 0) * 5),
        ("hexadecagonal", 16, "13|15|8", (13, 15, 8)),
    )
    if struct.calcsize("l") == 8:
        cases += (("stereo", 2, "1|4294967296", (1, 0)),)
    outputs = records = 0
    for layout, inputs, mapping, order in cases:
        source = payload(range(inputs))
        # One permutation through each planar storage type, the rest in S16.
        formats = ("u8p", "s16p", "s32p", "s64p", "fltp", "dblp") if mapping == "1|0" else ("s16p",)
        for planar in formats:
            for dest in ("s16le", "framecrc"):
                expected, observed = (render(exe, layout, planar, mapping, dest, source)
                                      for exe in (stock, candidate))
                for run in (expected, observed):
                    if run.returncode:
                        raise ValueError(f"{mapping}, {planar}: {run.stderr.decode()}")
                if expected.stdout != observed.stdout:
                    raise ValueError(f"{mapping}, {planar}: {dest} differs from stock")
                if dest == "s16le":
                    if observed.stdout != payload(order):
                        raise ValueError(f"{mapping}, {planar}: wrong channel permutation")
                else:
                    frames = [line for line in observed.stdout.splitlines() if line.startswith(b"0,")]
                    if len(frames) != 5:
                        raise ValueError(f"{mapping}: expected five frames, saw {len(frames)}")
                    records += len(frames)
                outputs += 1
    refusals = ("", "0-0|1-0", "2|0", "FC|FL", "1|0:channel_layout=mono",
                "0||1", "0-0|1", "FL-unknown", "0|x", "1|9223372036854775808",
                "FR-FL|FL-FR:channel_layout=FC+LFE")
    if struct.calcsize("l") == 4:
        refusals += ("1|4294967296",)
    for mapping in refusals:
        results = [render(exe, "stereo", "s16p", mapping, "s16le", payload(range(2)))
                   for exe in (stock, candidate)]
        if (results[0].returncode == 0 or results[0].returncode != results[1].returncode
                or any(run.stdout for run in results)):
            raise ValueError(f"expected matching refusal for channelmap={mapping!r}")
    print(f"channelmap: {outputs} identical outputs, {records} frame records, {len(refusals)} matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
