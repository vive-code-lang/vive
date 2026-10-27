"""Compare argument handling in real ffprobe and ffplay executables."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import wave


def run(tool, argv, folder, data):
    env = {**os.environ, "SDL_VIDEODRIVER": "dummy", "SDL_AUDIODRIVER": "dummy", "SDL_SHUTDOWN_DBUS_ON_QUIT": "1"}
    p = subprocess.run([tool, *argv], input=data, cwd=folder, env=env, capture_output=True, timeout=15)
    stderr = re.sub(rb" @ 0x[0-9a-fA-F]+\]", b" @ context]", p.stderr)
    if p.returncode < 0 or b"Sanitizer" in stderr or b"runtime error:" in stderr:
        raise AssertionError((argv, p.returncode, stderr))
    return p.returncode, p.stdout, stderr


def cases(tool):
    if tool == "ffprobe":
        flags = ["-v", "error", "-show_entries", "stream=codec_name:format=duration,size", "-of", "json"]
        literal = [*flags, "--", "-version"]
        rows = [
            ("file", [*flags, "audio.wav"], 0, b'"pcm_s16le"'),
            ("literal filename", literal, 0, b'"0.016000"'),
            ("pipe packets", ["-v", "error", "-show_packets", "-show_entries", "packet=pts,duration,size",
                              "-of", "json", "-i", "pipe:0"], 0, b'"duration": 128'),
            ("missing option value", ["-v", "error", "-show_entries"], 1, b"Missing argument"),
            ("option value is marker", ["-v", "error", "-of", "--", "audio.wav"], 1, b"Unknown output format"),
        ]
    else:
        flags = ["-hide_banner", "-v", "info", "-nodisp", "-nostats", "-autoexit", "-af", "ashowinfo"]
        literal = [*flags, "--", "-version"]
        samples = b"nb_samples:128 checksum:ACF67F80"
        rows = [
            ("file", [*flags, "audio.wav"], 0, samples),
            ("literal filename", literal, 0, samples),
            ("input option", [*flags, "-i", "audio.wav"], 0, samples),
            ("pipe", [*flags, "-f", "wav", "pipe:0"], 0, samples),
            ("missing option value", ["-v", "error", "-vf"], 1, b"Missing argument"),
        ]
    for first, second in (("audio.wav", "-invalid"), ("--", "audio.wav")):
        rows.append((f"two positional inputs {first} {second}", ["-v", "error", "--", first, second],
                     1, b"was already specified"))
    return literal, rows


def check(tool, stock, checked, mutant):
    with tempfile.TemporaryDirectory() as d:
        folder = Path(d)
        sample = folder / "audio.wav"
        with wave.open(str(sample), "wb") as wav:
            wav.setparams((1, 2, 8000, 128, "NONE", "not compressed"))
            wav.writeframes(bytes(range(256)))
        data = sample.read_bytes()
        (folder / "-version").write_bytes(data)
        literal, rows = cases(tool)
        records = []
        for label, argv, expected, marker in rows:
            a, b = [run(binary, argv, folder, data) for binary in (stock, checked)]
            assert a == b and b[0] == expected and marker in b[1] + b[2], (label, a, b)
            records.append(dict(case=label, argv=argv, status=b[0], stdout=b[1].decode(), stderr=b[2].decode()))
        mutation = None
        if mutant:
            status, output, errors = run(mutant, literal, folder, data)
            assert status == 0 and output.startswith(f"{tool} version 8.1.1 ".encode()), (output, errors)
            mutation = {"argv": literal, "changed_first_line": output.splitlines()[0].decode()}
    return {"tool": tool, "cases": records, "changed_checked_marker": mutation}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tool", choices=("ffprobe", "ffplay"), required=True)
    for name in ("stock", "checked", "report"):
        p.add_argument("--" + name, required=True, type=Path)
    p.add_argument("--mutant", type=Path)
    args = p.parse_args()
    report = check(args.tool, args.stock.resolve(), args.checked.resolve(),
                   args.mutant.resolve() if args.mutant else None)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(args.tool, len(report["cases"]), "option cases matched")
