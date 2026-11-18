"""Compare registered Matroska packet clocks, lacing and byte ownership."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import block, cluster, element, lace_wire, uint
from matroska.lacing.check import observe


def movie(tick, scale, mode=0, declared=0, groups=False, strip=False, delta=0):
    header = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, uint(0x2ad7b1, 1_000_000))
    audio = element(0xb5, struct.pack(">d", 8000)) + uint(0x9f, 1) + uint(0x6264, 16)
    track = uint(0xd7, 3) + uint(0x73c5, 43) + uint(0x83, 2) + element(0x86, b"A_PCM/INT/LIT")
    track += element(0x23314f, struct.pack(">d", scale)) + uint(0x23e383, 5_000_000) + element(0xe1, audio)
    if strip:
        settings = uint(0x4254, 3) + element(0x4255, b"\x11\x22")
        track += element(0x6d80, element(0x6240, element(0x5034, settings)))
    tracks = element(0x1654ae6b, element(0xae, track))
    frames = [b"\x01\x02", b"\x03\x04", b"\x05\x06"] if mode else [b"\x01\x02"]
    payload = lace_wire(frames, mode) if mode else frames[0]
    packet = block(3, delta, (mode << 1) | 0x80, payload)
    if groups:
        children = element(0xa1, packet) + uint(0x9b, declared) + element(0xfb, b"\xff")
        children += element(0x75a2, (-125_000).to_bytes(3, "big", signed=True))
        data = element(0xa0, children)
    else:
        data = element(0xa3, packet)
    return header + element(0x18538067, info + tracks + cluster(data, tick))


def grade(stock, checked, work):
    work.mkdir(parents=True, exist_ok=True)
    cases = {f"lace-{mode}-{label}": movie(103, 1, mode, 17, groups)
             for mode in range(4) for label,groups in (("simple",False),("group",True))}
    cases.update({"half-rate": movie(100, 2), "fractional": movie(103, 1.5, delta=-3),
                  "before-zero": movie(2, 1, delta=-4), "stripped": movie(73, 1, 2, strip=True),
                  "nan-scale": movie(23, float("nan")), "wide-cluster": movie(2**64 - 2, 1),
                  "wide-after-scale": movie(2**63, 0.5), "unknown-clock": movie(2**64-1, 1)})
    reports = {}
    for name, wire in cases.items():
        path = work/(name+".mkv")
        path.write_bytes(wire)
        for transport, src, data in (("file",path,None),("pipe","pipe:0",wire)):
            args = ["-fflags", "+noparse+nofillin", "-f", "matroska", "-show_packets", "-show_streams",
                    "-show_data", "-of", "json", src]
            baseline, candidate = (observe(arm/"ffprobe", args, data) for arm in (stock, checked))
            assert baseline == candidate, (name, transport, baseline, candidate)
            rc, output, diagnostics = baseline
            packets = json.loads(output).get("packets", [])
            assert rc == 0 and packets, (name, transport, diagnostics)
            if name == "half-rate":
                assert packets[0]["pts"] == 50
            if name.startswith("lace-"):
                assert len(packets) == (1 if "lace-0" in name else 3)
            if name == "stripped":
                assert [p["size"] for p in packets] == ["4"]*3
            reports[f"{name}-{transport}"] = [(p.get("pts"),p.get("duration"),p["size"]) for p in packets]
    return {"paired_commands":len(reports),"packets":reports}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock","checked","work","report"):
        cli.add_argument("--"+name,type=Path,required=True)
    a=cli.parse_args()
    report=grade(a.stock,a.checked,a.work)
    a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(report["paired_commands"], "paired file and pipe packet reads")
