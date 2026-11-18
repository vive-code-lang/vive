"""Exercise FFmpeg's registered Vorbis codecs and compare the products of two builds."""
import argparse
from array import array
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time
import wave


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parents[2]))
from ports.observations import InvalidInput, run_case, save_case
from upstream.registered_client import cached_client
from vorbis.build import CALLERS
from vorbis.observations import compare_product, first_different_byte, prefixes


def codec_imports(build, selected):
    imports = {}
    for unit, roots in CALLERS:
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


def commands(build, products, operation, name, source):
    """Construct public calls for one probe, including any intermediate products."""
    ffmpeg = [build / "ffmpeg", "-nostdin", "-v", "error"]
    if operation == "parser":
        yield name, name + ".trace", [cached_client(build, HERE / "check_api.c"), source]
    elif operation == "decode":
        args = [*ffmpeg, "-c:a", "vorbis", "-i", source, "-map", "0:a:0", "-c:a", "pcm_f32le"]
        yield name + "-frames", name + ".frames", [*args, "-f", "framehash", "-hash", "sha256", "-"]
        yield name + "-pcm", name + ".f32le", [*args, "-f", "f32le", "-"]
    elif operation in ("encode", "quality"):
        quality = ["-q:a", "4"] if operation == "quality" else []
        encoded = name + ".ogg"
        yield name + "-encode", encoded, [
            *ffmpeg, "-i", source, "-map", "0:a:0", "-c:a", "vorbis",
            "-strict", "experimental", *quality, "-fflags", "+bitexact", "-f", "ogg", "-"]
        yield name + "-packets", name + ".packets.json", [
            build / "ffprobe", "-v", "error", "-select_streams", "a:0", "-show_streams",
            "-show_packets", "-show_data_hash", "sha256", "-of", "json", products / encoded]
    else:
        raise ValueError(f"unknown Vorbis operation {operation!r}")


def probe(build, out, operation, name, source):
    products = out / "products"
    products.mkdir(parents=True, exist_ok=True)
    for label, product, argv in commands(build, products, operation, Path(name).name, source):
        with (products / product).open("wb") as stdout, (out / (label + ".log")).open("wb") as stderr:
            status = subprocess.run(argv, stdout=stdout, stderr=stderr).returncode
        yield label, product, argv, status


def ogg_inputs(samples):
    sources = sorted((samples / "vorbis").glob("*.ogg"))
    if not sources:
        raise ValueError(f"no Vorbis inputs in {samples}")
    return sources


def inputs(samples, directory):
    directory.mkdir(parents=True, exist_ok=True)
    for i, source in enumerate(ogg_inputs(samples)):
        copied = shutil.copyfile(source, directory / source.name)
        if i == 0:
            yield "parser", "parser-setup", copied
        yield "decode", source.stem, copied
    music = samples / "audio-reference/luckynight_2ch_44kHz_s16.wav"
    yield "encode", "music", shutil.copyfile(music, directory / music.name)
    short = directory / "transient.wav"
    input_pcm(short, 3073)
    yield "quality", "quality", short
    yield "encode", "tail", short


def capture(build, samples, out, fate):
    out.mkdir(parents=True, exist_ok=True)
    versions = {name: subprocess.check_output([build / name, "-version"], text=True).splitlines()[:3]
                for name in ("ffmpeg", "ffprobe")}
    result = {"machine": model(), "architecture": platform.machine(), "build": str(build),
              "versions": versions, "commands": {}, "products": [], "recipes": {}}
    result["selected"] = "#define CONFIG_LIBVIVE_VORBIS 1" in (build / "config.h").read_text().splitlines()
    result["imports"] = codec_imports(build, result["selected"])
    failures = []
    for operation, name, source in inputs(samples, out / "inputs"):
        for label, product, argv, status in probe(build, out, operation, name, source):
            result["recipes"][product] = {"input": source.name, "operation": operation,
                                           "name": name, "label": label}
            result["commands"][label] = {"status": status, "argv": list(map(str, argv))}
            result["products"].append(product)
            if status or not (out / "products" / product).stat().st_size:
                failures.append(label)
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


def compare(stock, checked, output):
    baseline, candidate = [(p / "snapshot.json").read_text() for p in (stock, checked)]
    baseline, candidate = json.loads(baseline), json.loads(candidate)
    failures = list(baseline["failures"]) + list(candidate["failures"])
    if baseline["selected"] or not candidate["selected"]:
        failures.append("expected a stock/Surface pair")
    if baseline.get("fate", {}).get("targets") != candidate.get("fate", {}).get("targets"):
        failures.append("different FATE results")
    unmatched = set()
    if "recipes" in baseline and "recipes" in candidate:
        if baseline["recipes"] != candidate["recipes"]:
            failures.append("different probe recipes")
        sources = [{r["input"] for r in snap["recipes"].values()} for snap in (baseline, candidate)]
        for name in sorted(sources[0] & sources[1]):
            if first_different_byte(stock / "inputs" / name, checked / "inputs" / name) is not None:
                unmatched.add(name)
                failures.append(f"different inputs for {name}")
    rows = {}
    result = {"machine": candidate["machine"], "architecture": candidate["architecture"],
              "stock": str(stock), "checked": str(checked), "products": rows, "failures": failures}
    for name in sorted(set(baseline["products"]) | set(candidate["products"])):
        a, b = [snap.get("recipes", {}).get(name) for snap in (baseline, candidate)]
        statuses = [snap["commands"][recipe["label"]]["status"] if recipe else None
                    for snap, recipe in ((baseline, a), (candidate, b))]
        rows[name], diff = compare_product(stock, checked, name, statuses)
        if diff is None:
            continue
        failures.append(name)
        if "first_difference" not in result:
            result["first_difference"] = diff.as_dict()
            print(diff, file=sys.stderr)
        if a and a == b and a["input"] not in unmatched and statuses[0] == 0 and "case" not in result:
            data = (stock / "inputs" / a["input"]).read_bytes()
            directory = output.with_name(output.name + ".case")
            save_case(directory, "vorbis", {"operation": a["operation"], "name": a["name"]}, data, diff)
            result["case"] = str(directory)
            print(f"Saved {name} to {directory}", file=sys.stderr)
    write_json(output, result)
    return bool(failures)


class BuildPair:
    def __init__(self, stock, checked, root):
        self.root = root
        self.builds = stock.resolve(), checked.resolve()
        self.dirs = root / "stock", root / "checked"
        codec_imports(self.builds[0], False)
        codec_imports(self.builds[1], True)

    def compare(self, options, data):
        operation = options["operation"]
        source = self.root / ("input.wav" if operation in ("encode", "quality") else "input.ogg")
        source.write_bytes(data)
        statuses = []
        for build, dest in zip(self.builds, self.dirs):
            status = {}
            for label, name, _, code in probe(build, dest, operation, options["name"], source):
                if dest == self.dirs[0] and (code or not (dest / "products" / name).stat().st_size):
                    log = (dest / (label + ".log")).read_text(errors="replace")
                    raise InvalidInput(f"stock {label} failed to produce a valid result ({code}): {log}")
                status[name] = code
            statuses.append(status)
        for name in sorted(statuses[0]):
            _, diff = compare_product(*self.dirs, name, [s[name] for s in statuses])
            if diff:
                return diff
        return None

    def focused_inputs(self, samples):
        short = self.root / "transient.wav"
        input_pcm(short, 3073)
        yield "quality", "quality", short
        encoded = self.dirs[0] / "products" / "quality.ogg"
        yield "decode", "roundtrip", encoded
        source = ogg_inputs(samples)[0] if samples else encoded
        yield "parser", "parser-setup", source
        if samples:
            yield "decode", source.stem, source


def replay(stock_build, build, case, *, reduce=None):
    if stock_build is None:
        raise ValueError("Vorbis replay requires --stock DIR")

    with tempfile.TemporaryDirectory(prefix="vorbis-replay-") as temp:
        pair = BuildPair(stock_build, build, Path(temp))
        return run_case(case, "vorbis", pair.compare, reduce=reduce, candidates=prefixes)


def focused(stock_build, build, samples):
    """Run a registered parser, decoder and encoder probe on each build."""
    try:
        with tempfile.TemporaryDirectory(prefix="vorbis-focused-") as temp:
            root = Path(temp)
            pair = BuildPair(stock_build, build, root)
            for operation, name, source in pair.focused_inputs(samples):
                data = source.read_bytes()
                options = {"operation": operation, "name": name}
                diff = pair.compare(options, data)
                if diff:
                    case = Path(tempfile.mkdtemp(prefix="vorbis-case-")) / "case"
                    save_case(case, "vorbis", options, data, diff)
                    print(f"{diff}\nSaved {name} to {case}", file=sys.stderr)
                    return 1
        print("Registered Vorbis parser, decoder and encoder match stock")
        return 0
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 2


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
