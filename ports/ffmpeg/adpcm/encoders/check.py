"""Compare public ADPCM encoder configuration, packet bytes, errors and flush."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def observe(build, dest, extra_objects=()):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(dest / "packets")
    cmd[1:1] = ["-I", str(build), "-I", str(build / "src"),
                str(HERE / "packets.c"), *map(str, extra_objects)]
    subprocess.run(cmd, cwd=build, check=True)
    with (dest / "packets.txt").open("wb") as stream:
        subprocess.run([dest / "packets"], stdout=stream, check=True)
    return (dest / "packets.txt").read_text().splitlines()


def qualify(stock, candidate, out, extra_objects=()):
    results = []
    for name, build, objects in (("stock", stock, ()), ("vive", candidate, extra_objects)):
        dest = out / name
        dest.mkdir(parents=True, exist_ok=True)
        results.append(observe(build, dest, objects))
    expected, actual = results
    if len(expected) != len(actual):
        raise ValueError(f"expected {len(expected)} observations, got {len(actual)}")
    context = ""
    ambient_byte = None
    affected = 0
    for i, (a, b) in enumerate(zip(expected, actual), 1):
        if a.startswith("open "):
            context = a
            case = a.split()
            ambient_byte = None
            if case[1] == "adpcm_ms" and case[2] == "1" and int(case[3]) and case[6] == "0":
                align = int(case[8])
                ambient_byte = 7 + (align - 7) // 2
        if a.startswith("packet ") and ambient_byte is not None:
            # The last upstream pack expression ORs an entire uninitialized
            # scratch byte into its final high nibble. The caller-provided
            # suffix after that byte must match, including its original fill.
            af, bf = a.split(), b.split()
            ap, bp = bytes.fromhex(af[-1]), bytes.fromhex(bf[-1])
            j = ambient_byte
            if (af[:-1] == bf[:-1] and ap[:j] == bp[:j] and
                    ap[j + 1:] == bp[j + 1:] and (ap[j] & bp[j]) == bp[j]):
                affected += 1
                continue
        if a != b:
            raise ValueError(f"line {i} after {context}, stock={a[:100]} vive={b[:100]}")
    packets = [line.split() for line in actual if line.startswith("packet ")]
    configurations = [line.split() for line in actual if line.startswith("open ")]
    subprocess.run([out / "vive" / "packets", "--empty-frontier"], check=True)
    return {
        "codecs": sorted({case[1] for case in configurations}),
        "open_attempts": len(configurations),
        "accepted_configurations": sum(int(case[6]) == 0 for case in configurations),
        "packets": len(packets),
        "packet_bytes": sum(int(row[1]) for row in packets),
        "mono_ms_trellis_packets": affected,
        "empty_frontier": "SWF returned AVERROR_INVALIDDATA and the next stereo packet matched a fresh context.",
        "comparison": "All event fields and packet bytes. One byte in each mono MS "
                      "trellis packet may contain extra set bits from uninitialized upstream scratch.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--vive", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    result = qualify(args.stock.resolve(), args.vive.resolve(), args.out.resolve())
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
