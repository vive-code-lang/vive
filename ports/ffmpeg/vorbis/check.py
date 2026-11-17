"""Exercise FFmpeg's registered Vorbis codecs and compare the products of two builds."""
import argparse
import filecmp
import json
import os
from pathlib import Path
import platform
import subprocess
import time
import wave
from array import array
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.registered_client import link_client
from upstream.packages.vorbis import package


def codec_imports(build, selected):
    imports = {}
    for unit, roots in ((package.caller, package.roots), *package.additional_callers):
        symbols = subprocess.check_output(["nm", "-u", build / (unit + ".o")], text=True)
        found = {line.split()[-1].lstrip("_") for line in symbols.splitlines() if line.split()}
        wanted = {"vive_" + name for name in roots}
        imports[unit] = sorted(found & wanted)
        if found & wanted != (wanted if selected else set()):
            raise ValueError(f"{unit} has unexpected Vorbis imports: {imports[unit]}")
    return imports


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def model():
    if platform.system() == "Darwin":
        return subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    text = Path("/proc/cpuinfo").read_text()
    return next(line.split(":", 1)[1].strip() for line in text.splitlines() if line.startswith("model name"))


def input_pcm(path, frames):
    # A deterministic stereo transient followed by a short final frame.
    pcm = array("h")
    for i in range(frames):
        left = (i * 12347 + (i * i >> 4)) % 65536 - 32768
        right = 0 if i % 53 < 17 else (i * 3079) % 65536 - 32768
        pcm.extend((left, right))
    if sys.byteorder != "little":
        pcm.byteswap()
    with wave.open(str(path), "wb") as wav:
        wav.setparams((2, 2, 44100, 0, "NONE", "not compressed"))
        wav.writeframes(pcm.tobytes())


def capture(build, samples, out, fate):
    out.mkdir(parents=True, exist_ok=True)
    products = out / "products"
    products.mkdir(exist_ok=True)
    ffmpeg = build / "ffmpeg"
    ffprobe = build / "ffprobe"
    versions = {name: subprocess.check_output([build / name, "-version"], text=True).splitlines()[:3]
                for name in ("ffmpeg", "ffprobe")}
    names = sorted((samples / "vorbis").glob("*.ogg"))
    if not names:
        raise ValueError(f"no Vorbis inputs in {samples}")
    result = {"machine": model(), "architecture": platform.machine(), "build": str(build),
              "versions": versions, "commands": {}, "products": []}
    result["selected"] = "#define CONFIG_LIBVIVE_VORBIS 1" in (build / "config.h").read_text().splitlines()
    result["imports"] = codec_imports(build, result["selected"])
    failures = []

    def run(label, command, output):
        path = products / output
        with path.open("wb") as stdout, (out / (label + ".log")).open("wb") as stderr:
            status = subprocess.run(command, stdout=stdout, stderr=stderr).returncode
        result["commands"][label] = {"status": status, "argv": list(map(str, command))}
        result["products"].append(output)
        if status or not path.stat().st_size:
            failures.append(label)
        return path

    api = link_client(build, HERE / "check_api.c", out / "check-api")
    run("parser-setup", [api, names[0]], "parser-setup.trace")

    for src in names:
        # Frame boundaries, timestamps and hashes over interleaved IEEE float PCM
        # expose differences that a one-off S16 reference comparison could miss.
        args = [ffmpeg, "-nostdin", "-v", "error", "-c:a", "vorbis", "-i", src,
                "-map", "0:a:0", "-c:a", "pcm_f32le"]
        run(src.stem + "-frames", [*args, "-f", "framehash", "-hash", "sha256", "-"],
            src.stem + ".frames")
        run(src.stem + "-pcm", [*args, "-f", "f32le", "-"], src.stem + ".f32le")

    short = out / "transient.wav"
    input_pcm(short, 3073)
    wav = samples / "audio-reference/luckynight_2ch_44kHz_s16.wav"
    for label, src, options in (("music", wav, ()), ("quality", short, ("-q:a", "4")),
                                 ("tail", short, ())):
        # A deterministic Ogg serial allows comparing the headers and packet bytes,
        # including priming and final padding. Probe the packet timeline separately.
        args = [ffmpeg, "-nostdin", "-v", "error", "-i", src, "-map", "0:a:0", "-c:a", "vorbis",
                "-strict", "experimental", *options, "-fflags", "+bitexact", "-f", "ogg", "-"]
        encoded = run(label + "-encode", args, label + ".ogg")
        run(label + "-packets", [ffprobe, "-v", "error", "-select_streams", "a:0", "-show_streams",
                                "-show_packets", "-show_data_hash", "sha256", "-of", "json", encoded],
            label + ".packets.json")
    if fate:
        parallel = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count()
        names = subprocess.check_output(["make", "-s", "fate-list", "SAMPLES=" + str(samples)],
                                        cwd=build, text=True).split()
        targets = sorted(t for t in names if "vorbis" in t.lower() and t.startswith("fate-"))
        expected = {f"fate-vorbis-{i}" for i in range(1, 21)} | {
            "fate-vorbis-encode-1", "fate-vorbis-1833-chapters"}
        missing = sorted(expected.difference(targets))
        if missing:
            failures.extend(missing)
        start = time.time_ns()
        command = ["make", "-j" + str(parallel), "-k", "SAMPLES=" + str(samples), *targets]
        with (out / "fate.log").open("wb") as log:
            status = subprocess.run(command, cwd=build, stdout=log, stderr=subprocess.STDOUT).returncode
        verdicts = {}
        for target in targets:
            path = build / "tests/data/fate" / (target.removeprefix("fate-") + ".rep")
            verdict = None
            if path.exists() and path.stat().st_mtime_ns >= start:
                verdict = path.read_text().split(":", 2)[1]
            verdicts[target] = verdict
            if verdict != "0":
                failures.append(target)
        if status:
            failures.append("make fate")
        result["fate"] = {"make_status": status, "targets": verdicts, "missing": missing,
                          "argv": command}
    result["failures"] = failures
    write_json(out / "snapshot.json", result)
    return bool(failures)


def difference(left, right):
    with left.open("rb") as a, right.open("rb") as b:
        offset = 0
        while True:
            x, y = a.read(1 << 20), b.read(1 << 20)
            if x != y:
                at = next((i for i, (vx, vy) in enumerate(zip(x, y)) if vx != vy), min(len(x), len(y)))
                return offset + at
            if not x:
                return None
            offset += len(x)


def compare(stock, checked, output):
    baseline, candidate = [(p / "snapshot.json").read_text() for p in (stock, checked)]
    baseline, candidate = json.loads(baseline), json.loads(candidate)
    failures = list(baseline["failures"]) + list(candidate["failures"])
    if baseline["selected"] or not candidate["selected"]:
        failures.append("expected a stock/Surface pair")
    if baseline.get("fate", {}).get("targets") != candidate.get("fate", {}).get("targets"):
        failures.append("different FATE results")
    rows = {}
    for name in sorted(set(baseline["products"]) | set(candidate["products"])):
        a, b = [p / "products" / name for p in (stock, checked)]
        same = a.exists() and b.exists() and filecmp.cmp(a, b, shallow=False)
        rows[name] = {"equal": same, "bytes": [p.stat().st_size if p.exists() else None for p in (a, b)]}
        if not same:
            failures.append(name)
            if a.exists() and b.exists():
                rows[name]["first_different_byte"] = difference(a, b)
    result = {"machine": candidate["machine"], "architecture": candidate["architecture"],
              "stock": str(stock), "checked": str(checked), "products": rows, "failures": failures}
    write_json(output, result)
    return bool(failures)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="command", required=True)
    cap = cmd.add_parser("capture", help="capture products from one FFmpeg build")
    cap.add_argument("--build", type=Path, required=True)
    cap.add_argument("--samples", type=Path, required=True)
    cap.add_argument("--out", type=Path, required=True)
    cap.add_argument("--fate", action="store_true", help="run named Vorbis FATE cases in a private build")
    cmp = cmd.add_parser("compare", help="compare captured products byte for byte")
    cmp.add_argument("stock", type=Path)
    cmp.add_argument("checked", type=Path)
    cmp.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "capture":
        return capture(args.build.resolve(), args.samples.resolve(), args.out.resolve(), args.fate)
    return compare(args.stock, args.checked, args.out)


if __name__ == "__main__":
    raise SystemExit(main())
