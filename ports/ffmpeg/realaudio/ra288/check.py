"""Check the RealAudio 28.8 registration, public frame behavior and exact float PCM."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.registered_client import link_client

SAMPLES = ("real/ra_288.rm", "realaudio/ra4_288.ra", "realaudio/ra4-288.ra")


def packets():
    # The alternating six- and seven-bit selectors cover both codebook banks.
    data = bytearray()
    for row in range(128):
        word = pos = 0
        for i in range(32):
            width = 6 + (i % 2)
            gain = (row + i*3) % 8
            vector = (row + i*19) % (1 << width)
            word |= (gain | vector << 3) << pos
            pos += 3 + width
        data.extend(word.to_bytes(38, "little"))
    return data


def command(*args):
    return subprocess.run(args, capture_output=True, check=True).stdout


def check(pair, samples, temp):
    builds = (pair / "stock", pair / "vive")
    report = dict(machine=platform.machine(), fate=[], imports={}, official={}, public={})
    clients = []
    for build in builds:
        subprocess.run(["make", "SAMPLES=" + str(samples), "fate-ra-288"], cwd=build, check=True,
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(pair)})
        result = (build / "tests/data/fate/ra-288.rep").read_text().split(":", 2)[:2]
        assert result == ["ra-288", "0"], result
        report["fate"].append(build.name)
        syms = {l.split()[-1].lstrip("_") for l in command("nm","-u",build/"libavcodec/ra288.o").decode().splitlines() if l.split()}
        imports = sorted(s for s in syms if s.startswith("vive_"))
        assert imports == ([] if build.name == "stock" else ["vive_ra288_open","vive_ra288_packet","vive_ra288_receive"])
        report["imports"][build.name] = imports
        clients.append(link_client(build, HERE / "client.c", temp / build.name))
    for file in SAMPLES:
        outputs = [command(b/"ffmpeg", "-v","error","-threads","1","-i",samples/file, "-map","0:a:0",
                           "-c:a","pcm_f32le","-f","f32le","pipe:1") for b in builds]
        if outputs[0] != outputs[1] or not outputs[0]:
            idx = next((i//4 for i,(a,b) in enumerate(zip(*outputs)) if a != b), min(map(len,outputs))//4)
            raise ValueError((file, "first differing float", idx, list(map(len,outputs))))
        report["official"][file] = {"samples":len(outputs[0])//4, "pcm_bytes":len(outputs[0])}

    data = packets()
    source = temp/"coded"
    normal = None
    cases = [(name, 38, 0) for name in ("normal","pairs","flush","replay","bitexact","deny","short")]
    cases += [("alignment",n,0) for n in (0,37,39)]
    cases += [("round",38,mode) for mode in (1,2,3)]
    for name, align, rounding in cases:
        label = f"{name}-{align}-{rounding}"
        source.write_bytes(data + data[:21] if name == "short" else data)
        observations = []
        for exe in clients:
            dest = temp/(exe.name + ".pcm")
            r = subprocess.run([exe,source,dest,str(align),name,str(rounding)],capture_output=True,check=True)
            observations.append((r.stdout, r.stderr, dest.read_bytes()))
        a,b = observations
        if a != b:
            idx = next((i//4 for i,(x,y) in enumerate(zip(a[2],b[2])) if x != y), min(len(a[2]),len(b[2]))//4)
            raise ValueError((label, "first differing float", idx, "same public events", a[:2] == b[:2], list(map(len,(a[2], b[2])))))
        trace = a[0].decode().splitlines()
        frames = [l for l in trace if l.startswith("frame ")]
        if name == "normal":
            normal = a[2]
            assert len(frames) == 128 and len(normal) == len(frames)*640
        if name in ("pairs","bitexact","flush"):
            assert a[2] == normal
        if name == "flush":
            assert "flush" in trace
        if name == "replay":
            assert len(frames) == 129 and a[2][:-640] == normal and a[2][-640:] != normal[:640]
        if name == "deny":
            assert len(frames) == 1 and "allocation refused" in trace
        if name == "short":
            assert len(frames) == 128 and b"too small [21<38]" in a[1]
        if name == "alignment":
            assert trace[0] != "open 0" and not frames and b"unsupported block align" in a[1]
        report["public"][label] = dict(events=len(trace), frames=len(frames), pcm_bytes=len(a[2]),
                                      warnings=dict(Counter(a[1].decode().splitlines())))
    return report


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--samples",type=Path,required=True)
    p.add_argument("--report",type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as td:
        result=check(args.out.resolve(),args.samples.resolve(),Path(td))
    if args.report:
        args.report.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
