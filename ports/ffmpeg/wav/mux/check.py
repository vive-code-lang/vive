"""Compare the registered RIFF/RF64 muxer against FFmpeg 8.1.1."""
import argparse
import itertools
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link

U32_MAX = (1 << 32) - 1


def client(build, exe, objects):
    cmd = client_link(build)
    at = cmd.index("ffprobe_g")
    src = (build / "src").resolve()
    cmd[at:at + 1] = [exe, "-std=c17", "-D_GNU_SOURCE", "-I", build, "-I", src,
                       "-I", src / "compat/stdbit", HERE / "probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)


def observe(exe, path, case):
    run = subprocess.run([exe, path, *map(str, case)], check=True, capture_output=True)
    trace = run.stdout
    log = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ context", run.stderr)
    # Fresh sparse files have zeros between writes. Compare the regions touched
    # by the sink, including the final contents of any overwritten RIFF fields.
    ranges = sorted(set((int(pos), int(n)) for pos, n in re.findall(rb"^write (\d+) (\d+)$", trace, re.M)))
    with path.open("rb") as f:
        data = []
        for pos, n in ranges:
            f.seek(pos)
            data.append(f.read(n))
    return trace, log, path.stat().st_size, data


def callback_cases(stock, candidate, out, objects):
    clients = [out / "stock-avio", out / "surface-avio"]
    client(stock, clients[0], [])
    client(stock if objects else candidate, clients[1], objects)
    modes = ("never", "auto", "always")
    cases = [(m, c, sk, buf, 0, 3, 0, 0, 2)
             for m, c, sk, buf in itertools.product(modes, ("s16", "alaw"), (0, 1), (13, 4096))]
    cases.extend((m, "alaw", 1, 13, 0, pts, 0, 0, 2) for m in modes
                 for pts in (U32_MAX - 2, U32_MAX - 1, U32_MAX, U32_MAX + 15))
    cases.extend((m, "alaw", 1, 13, 0, 0, 0, 0, 0) for m in modes)
    cases.extend(("always", "alaw", 1, 13, 0, 3, w, s, 2)
                 for w, s in ((1, 0), (3, 0), (8, 0), (0, 1), (0, 2), (0, 5)))
    cases.extend((m, "s16", 1, 13, n, 3, 0, 0, 2) for m in modes
                 for n in (U32_MAX - 1, U32_MAX, U32_MAX + 1))
    baseline = observe(clients[0], out / "position.wav", ("auto", "s16", 1, 13, 0, 3, 0, 0, 2))
    data = int(re.search(rb"header 0 (\d+)", baseline[0])[1])
    cases.extend(("auto", "s16", 1, 13, U32_MAX + delta - data, 3, 0, 0, 2) for delta in (7, 9, 19))
    cases.extend(("never", "s16", 1, 1, 0, 3, 0, 0, 2, v) for v in ("rebind", "bext-rebind"))
    cases.extend(("auto", "alaw", 1, 13, 0, 3, 0, 0, 2, v) for v in ("chapters", "nopoints", "duration32", "unsupported"))
    names = ("stock.wav", "surface.wav")
    for case in cases:
        old, new = [observe(e, out / n, case) for e, n in zip(clients, names)]
        if old != new:
            raise ValueError(f"AVIO mismatch for {case}; retained both files in {out}\n{old[:3]}\n{new[:3]}")
        if case[-1] == "rebind" and b"rebound 1 alternate 0" not in old[0]:
            raise ValueError("AVIO callback did not rebind the test context")
        if case[-1] == "bext-rebind" and not re.search(rb"rebound 1 alternate [1-9]", old[0]):
            raise ValueError("callback did not move Broadcast Wave fields to the alternate AVIO")
    print(f"{len(cases)} sparse, failing, nonseekable and retained-AVIO callback histories matched")


def media_cases(stock, candidate, samples, out):
    wav = samples / "wav/FLCL_Ending_My-short.wav"
    wave64 = samples / "w64/w64-pcm16.w64"
    historical = samples / "wav/200828-005.wav"
    base = list(itertools.product((wav, wave64), ("pcm_s16le", "pcm_alaw", "adpcm_ima_wav"),
                                   ("never", "auto", "always"), ("file", "pipe")))
    cases = [(src, codec, mode, carrier, "off", {}) for src, codec, mode, carrier in base]
    cases.extend((wave64, "pcm_s16le", m, c, peak, {}) for m, c, peak
                 in itertools.product(("auto", "always"), ("file", "pipe"), ("on", "only")))
    for ref, umid in (("18446744073709551615", "0123456789abcdef" * 9),
                      ("-9223372036854775890", "  -0x11z00000000" * 4),
                      (" +0109tail", "ffffFFFFffffFFFF" + "01234567")):
        meta = {"description": "D" * 257, "originator": "capture", "time_reference": ref,
                "umid": "!!" + umid, "coding_history": "first\r\nsecond"}
        cases.extend((historical, "pcm_s16le", "auto", c, "off", meta) for c in ("file", "pipe"))
    for i, (src, codec, mode, carrier, peak, meta) in enumerate(cases):
        observations = []
        for name, build in (("stock", stock), ("surface", candidate)):
            output = out / (name + "-sample.wav")
            args = [build / "ffmpeg", "-nostdin", "-v", "error", "-y", "-threads", "1", "-i", src,
                    "-t", "0.5", "-map", "0:a:0", "-map_metadata", "-1", "-ar", "8000", "-ac", "1",
                    "-c:a", codec, "-threads:a", "1", "-fflags", "+bitexact", "-flags:a", "+bitexact",
                    "-rf64", mode, "-write_bext", "1", "-write_peak", peak, "-peak_block_size", "32"]
            for key, value in {"title": "Vive RIFF", **meta}.items():
                args.extend(["-metadata", key + "=" + value])
            encoded = subprocess.run([*args, "-f", "wav", output if carrier == "file" else "pipe:1"],
                                     capture_output=True, check=True)
            wire = output.read_bytes() if carrier == "file" else encoded.stdout
            probe = subprocess.run([build / "ffprobe", "-v", "error", "-f", "wav", "-show_entries",
                                    "stream=codec_name,sample_rate,channels,duration_ts:packet=pos,size",
                                    "-of", "json", "pipe:0"], input=wire, capture_output=True)
            pcm = subprocess.run([build / "ffmpeg", "-v", "error", "-threads", "1", "-f", "wav",
                                  "-i", "pipe:0", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"],
                                 input=wire, capture_output=True)
            observations.append((wire, probe.returncode, probe.stdout, pcm.returncode, pcm.stdout))
        if observations[0] != observations[1]:
            raise ValueError(f"media mismatch for {i}: {src.name}, {codec}, {mode}, {carrier}, {peak}, {meta}")
    print(f"{len(cases)} donor file/pipe byte, packet and decoded-PCM histories matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path)
    parser.add_argument("--object", action="append", type=Path, default=[])
    args = parser.parse_args()
    stock, candidate, out = (p.resolve() for p in (args.stock, args.candidate, args.out))
    out.mkdir(parents=True, exist_ok=True)
    callback_cases(stock, candidate, out, [o.resolve() for o in args.object])
    if args.samples:
        media_cases(stock, candidate, args.samples.resolve(), out)
