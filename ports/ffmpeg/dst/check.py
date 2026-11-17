"""Compare public DST decoding against pinned FFmpeg and an independent raw DSD stream."""
import argparse
import errno
import json
from pathlib import Path
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from dst.fixtures import cases
from upstream.avclient import client_link
from upstream.avcodec_client import compile_client


def client(stock, product, exe):
    if (product/"ffbuild/config.mak").exists():
        return compile_client(product, HERE/"api.c", exe)
    # A relinked upstream archive uses the stock product's other libraries.
    cmd = client_link(stock)
    cmd[cmd.index("ffprobe_g")] = exe
    index = next(i for i, flag in enumerate(cmd) if flag in ("libavcodec/libavcodec.a", "-lavcodec"))
    cmd[index:index + 1] = [product/"libavcodec.a", product/"link/libvive_dst.a"]
    cmd[1:1] = ["-std=c17", "-I.", "-Isrc", HERE/"api.c"]
    subprocess.run(cmd, cwd=stock, check=True)
    return exe


def run(exe, codec, case, packets, output):
    data = bytearray()
    for packet in packets:
        if packet == "flush":
            data.extend(struct.pack("<I", 0xffffffff))
        else:
            data.extend(struct.pack("<I", len(packet)))
            data.extend(packet)
    p = subprocess.run([exe, codec, str(case.channels), str(case.rate), str(case.fill),
                        str(case.fail_at), output], input=data, capture_output=True, check=True)
    return p.stdout, p.stderr, output.read_bytes()


def verify(stock, candidate, work, out):
    clients = (client(stock, stock, work/"control"), client(stock, candidate, work/"test"))
    results = []
    for case in cases():
        rows = [run(p, "dst", case, case.packets, work/"audio") for p in clients]
        if rows[0] != rows[1]:
            for label, (trace, messages, pcm) in zip(("stock", "vive"), rows):
                for suffix, data in (("trace", trace), ("log", messages), ("pcm", pcm)):
                    (out/f"{case.name}-{label}.{suffix}").write_bytes(data)
            raise ValueError(f"{case.name} differs; transcripts and float bytes are in {out}")
        trace, messages, pcm = rows[0]
        events = trace.decode().splitlines()
        if case.diagnostic and case.diagnostic not in messages.decode():
            raise ValueError((case.name, "expected diagnostic", case.diagnostic, messages))
        if case.reference is not None:
            _, _, expected = run(clients[0], "dsd_msbf", case, case.reference, work/"direct")
            if not expected or pcm != expected:
                first = next((i for i, (a, b) in enumerate(zip(pcm, expected)) if a != b), None)
                raise ValueError((case.name, "raw DSD mismatch", first, len(pcm), len(expected)))
        else:
            statuses = [int(e.split()[1 if e.startswith("open ") else -1]) for e in events
                        if e.startswith(("open ", "send ", "receive "))]
            if not any(s < 0 and s not in (-errno.EAGAIN, -541478725) for s in statuses):
                raise ValueError((case.name, "malformed input was accepted", events))
            expected_frames = 2 if len(case.packets) == 3 else 0
            if sum(e.startswith("frame ") for e in events) != expected_frames:
                raise ValueError((case.name, "unexpected frame count", events))
        results.append(dict(case=case.name, events=len(events), diagnostics=len(messages.splitlines()),
                            frames=sum(e.startswith("frame ") for e in events), bytes=len(pcm),
                            raw_dsd_oracle=case.reference is not None))
    return results


def fate(stock, build, samples, work):
    work.mkdir()
    (work/"tests/data/fate").mkdir(parents=True)
    (work/"ffmpeg").symlink_to(build/"ffmpeg")
    for tool in ("base64", "tiny_psnr"):
        (work/"tests"/tool).symlink_to(stock/"tests"/tool)
    record = samples/"dst/dst-64fs44-2ch.dff"
    reference = samples/"dst/dst-64fs44-2ch.pcm"
    driver = stock/"src/tests/fate-run.sh"
    subprocess.run([driver, "fate-dsf-dst", samples, "", work, "pcm -i " + shlex.quote(str(record)),
                    "oneoff", reference], cwd=work, check=True)
    receipt = (work/"tests/data/fate/dsf-dst.rep").read_text().strip()
    if receipt.split(":")[:2] != ["dsf-dst", "0"]:
        raise ValueError(receipt)
    return receipt


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--candidate", type=Path, required=True)
    p.add_argument("--samples", type=Path)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    stock, candidate, out = a.stock.resolve(), a.candidate.resolve(), a.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=out) as temp:
        work = Path(temp)
        rows = verify(stock, candidate, work, out)
        result = dict(cases=rows)
        if a.samples:
            subprocess.run(["make", "tests/base64", "tests/tiny_psnr"], cwd=stock, check=True)
            result["fate"] = {label: fate(stock, build, a.samples.resolve(), work/label)
                              for label, build in (("stock", stock), ("vive", candidate))}
    (out/"result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(rows)} public DST sequences, {sum(r['frames'] for r in rows)} frames, "
          f"{sum(r['raw_dsd_oracle'] for r in rows)} independently authored DSD streams")


if __name__ == "__main__":
    main()
