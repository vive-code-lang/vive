"""Measure complete registered raw PCM FFprobe commands and verify every printed packet."""
import argparse
import csv
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE.parent))
import sibling_ticks
from original_bench import measure
from prepare import SPEC, options, products


def command(path):
    return ["-v", "error", "-f", "s16le", "-sample_rate", "44100", "-ch_layout", "stereo",
            "-show_packets", "-show_entries", "packet=pos,size,pts,dts,duration", "-of", "csv=p=0", str(path)]


def imports(build, recorded):
    result = {}
    for role, objects in recorded.items():
        result[role] = {}
        for obj, names in objects.items():
            path = build / role / "libavformat" / (obj + ".o")
            symbols = subprocess.check_output(["nm", "-u", path], text=True)
            actual = sorted(line.split()[-1] for line in symbols.splitlines() if line.split()[-1].startswith("vive_"))
            if actual != sorted(names):
                raise ValueError(f"{role} {obj}.o: registered imports {actual}, expected {names}")
            result[role][obj] = actual
    return result


def packet_output(build, size, directory):
    path = directory / f"stereo-{size}.s16le"
    path.write_bytes(bytes(range(256)) * (size // 256))
    observed = {}
    for role in ("stock", "vive"):
        child = subprocess.run([build / role / "ffprobe", *command(path)], capture_output=True, check=True)
        if child.stderr:
            raise ValueError(child.stderr.decode())
        observed[role] = child.stdout
    expected = [[pos // 4, pos // 4, 4096, 16384, pos] for pos in range(0, size, 16384)]
    actual = [list(map(int, row)) for row in csv.reader(observed["stock"].decode().splitlines())]
    if actual != expected or observed["stock"] != observed["vive"]:
        raise ValueError(f"packet timestamps, sizes, positions or complete CSV differ at {size} bytes")
    return path, observed["stock"].decode()


def callbacks(build, edition, path):
    names = ["vive_pcm_packet_size"] if edition == "size" else ["vive_pcm_raw_header", "vive_pcm_raw_read"]
    script = ["set pagination off", "set confirm off"]
    for name in names:
        script += [f"set $calls_{name} = 0", f"break {name}", "commands", "silent",
                   f"set $calls_{name} = $calls_{name} + 1", "continue", "end"]
    script.append("run")
    script.extend(f'printf "PCM_CALLBACK {name} %d\\n", $calls_{name}' for name in names)
    with tempfile.TemporaryDirectory() as temporary:
        instructions = Path(temporary) / "commands"
        instructions.write_text("\n".join(script) + "\n")
        observed = subprocess.run(["gdb", "-nx", "-batch", "-x", instructions, "--args",
                                   build / "vive/ffprobe_g", *command(path)], capture_output=True, text=True, check=True)
    counts = {name: int(n) for name, n in re.findall(r"^PCM_CALLBACK (\w+) (\d+)$", observed.stdout, re.M)}
    if set(counts) != set(names) or any(n == 0 for n in counts.values()):
        raise ValueError(f"raw PCM registered callbacks were not observed: {counts}")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edition", choices=SPEC["editions"])
    options(parser)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--full", action="store_true", help="run all 24 original balanced pairs per input")
    parser.add_argument("--callbacks", action="store_true", help="count actual registered calls with GDB outside timing")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("the recorded FFprobe ELF products require Linux x86-64")
    original = json.loads((HERE / "original.json").read_text())[args.edition]
    build = products(args)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    metadata = original["normal"]
    recorded = (metadata["object_imports"] if args.edition == "read" else
                {role: {"pcm": metadata[role + "_pcm_object_imports"]} for role in ("stock", "vive")})
    result = {"edition": args.edition, "source": SPEC["editions"][args.edition]["revision"],
              "issuer": SPEC["issuer"], "upstream": SPEC["upstream"], "imports": imports(build, recorded),
              "cpu": cpu, "outputs": {}}
    with tempfile.TemporaryDirectory() as temporary:
        for size in (65536, 16777216):
            path, output = packet_output(build, size, Path(temporary))
            result["outputs"][str(size)] = output
            if size == 65536 and args.callbacks:
                result["callback_counts_64k"] = callbacks(build, args.edition, path)
    sibling = sibling_ticks.sibling_of(cpu)
    before = sibling_ticks.sample(sibling)
    result["timing"] = measure(build, 24 if args.full else 2)
    result["cpu_observation"] = sibling_ticks.delta(sibling, before, sibling_ticks.sample(sibling))
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"edition": args.edition, "paired_process_clocks": sum(len(r["trials_ns"]) for r in result["timing"]["media"]),
                      "packets": [r["packets"] for r in result["timing"]["media"]],
                      "callback_counts_64k": result.get("callback_counts_64k", {})}))


if __name__ == "__main__":
    main()
