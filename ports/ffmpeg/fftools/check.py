"""Exercise FFmpeg's checked option groups through the actual command line."""
import argparse
import errno
import json
from pathlib import Path
import struct
import subprocess
import tempfile


def invoke(binary, args, folder, stdin=b"", prefix=("-hide_banner", "-loglevel", "debug"), apply=False):
    p = subprocess.run([binary, *prefix, *args],
                       cwd=folder, input=stdin, capture_output=True)
    if p.returncode < 0 or b"Sanitizer" in p.stderr or b"runtime error:" in p.stderr:
        raise AssertionError((args, p.returncode, p.stderr[-1500:]))
    start = p.stderr.find(b"Splitting the commandline.\n")
    if start < 0:
        raise AssertionError((args, "parser was not reached", p.stderr[:300]))
    trace = p.stderr[start:]
    if apply:
        events = (b"Parsing a group of options:", b"Applying option ", b"Successfully parsed a group",
                  b"Option ", b"Invalid duration for option", b"Error reading the value for option",
                  b"Failed to set value", b"Error parsing options for")
        return p.returncode, b"\n".join(line for line in trace.splitlines() if line.startswith(events)), p.stdout
    end = b"Finished splitting the commandline.\n"
    if end in trace:
        trace = trace[:trace.index(end) + len(end)]
    return p.returncode, trace, p.stdout


def application(stock, checked, folders, raw, scope_mutant):
    input_args = ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "a.raw"]
    sink = ["-f", "s16le", "pipe:1"]
    bad = -errno.EINVAL & 255
    wrong_output = [*input_args, "-re", "-shortest", *sink]
    cases = [
        ("global and stream specifier", ["-y", "-nostdin", *input_args, "-map", "0:a", "-c:a:0", "pcm_s16le", *sink],
         0, b"Applying option c:a:0", None, raw),
        ("file-backed format", [*input_args, "-/f", "opt.txt", "pipe:1"],
         0, b"Applying option /f", None, raw),
        ("duration setter", [*input_args, "-t", "0.002", *sink],
         0, b"Successfully parsed a group of options.", None, raw[:32]),
        ("input option on output", wrong_output, bad, b"cannot be applied to output", b"Applying option shortest", b""),
        ("output option on input", ["-shortest", *input_args, *sink],
         bad, b"cannot be applied to input", b"Applying option f ", b""),
        ("failed duration stops writes", [*input_args, "-t", "bad", "-shortest", *sink],
         bad, b"Invalid duration for option t: bad", b"Applying option shortest", b""),
        ("failed file-backed value preserves destination", ["-y", *input_args, "-/f", "missing", "-shortest", "keep.raw"],
         bad, b"Error reading the value for option 'f' from file: missing", b"Applying option shortest", b""),
        ("failed map callback stops writes", [*input_args, "-map", "no:such", "-shortest", *sink],
         bad, b"Failed to set value 'no:such' for option 'map'", b"Applying option shortest", b""),
        ("successful help stops global writes", ["-h", "encoder=pcm_s16le", "-y"],
         0, b"Applying option h ", b"Applying option y ", None),
    ]
    sentinel = b"keep existing output"
    for folder in folders:
        (folder / "keep.raw").write_bytes(sentinel)
    records = []
    for label, args, expected, required, absent, media in cases:
        a, b = [invoke(binary, args, cwd, apply=True) for binary, cwd in zip((stock, checked), folders)]
        status, trace, output = a
        assert a == b and status == expected and required in trace, (label, a, b)
        assert absent is None or absent not in trace, (label, trace)
        if media is None:
            assert b"pcm_s16le" in output, label
        else:
            assert output == media, label
        assert all((folder / "keep.raw").read_bytes() == sentinel for folder in folders), label
        records.append({"case": label, "argv": args, "exit": status, "trace": trace.decode().splitlines(),
                        "stdout_bytes": len(output)})
    mutation = None
    if scope_mutant:
        status, trace, output = invoke(scope_mutant, wrong_output, folders[1], apply=True)
        assert status == 0 and b"Applying option re " in trace and output == raw, (status, trace)
        mutation = {"argv": wrong_output, "stock_exit": bad, "changed_exit": status,
                    "changed_trace": trace.decode().splitlines(), "changed_pcm_bytes": len(output)}
    return {"cases": records, "changed_checked_scope": mutation}


def check(stock, checked, mutant=None, allocation=None, scope_mutant=None):
    raw = b"".join(struct.pack("<h", (i * 719) % 30001 - 14000) for i in range(1024))
    fmt = ["-f", "s16le", "-ar", "8000", "-ac", "1"]
    file = [*fmt, "-i", "a.raw"]
    sink = ["-map", "0:a:0", "-c:a", "pcm_s16le", "-f", "s16le", "-"]
    cases = [
        ("empty", []), ("empty filename", [""]), ("stdin filename", ["-"]),
        ("marker at end", ["--"]), ("literal option", ["--", "-missing"]),
        ("consecutive markers", ["--", "--", "-missing", "-i"]),
        ("marker resets", ["--", "-literal", "-missing"]),
        ("triple dash", ["---"]), ("ordinary long option", ["--no_such_option"]),
        ("unknown value", ["-unknown", "-y"]), ("name equals", ["-threads=1"]),
        ("negative boolean", ["-nostdin"]), ("negate nonbool", ["-nof"]),
        ("global flag", ["-y"]), ("required missing", ["-f"]),
        ("named separator missing", ["-i"]), ("input dash name", ["-i", "-not-an-option"]),
        ("zero-length group argument", ["-i", ""]), ("input as option argument", ["-f", "-i"]),
        ("no next AVOption", ["-threads"]), ("registered AVOption", ["-threads", "1"]),
        ("invalid AVOption", ["-sws_flags", "not-a-scaler"]), ("negated AVOption collision", ["-noauto_conversion_filters", "-y"]),
        ("refused AVOption", ["-srcw", "320"]),
        ("per-file trailing", ["-map", "0:v"]), ("slash key", ["-/f", "opt.txt"]),
        ("slash with stream specifier", ["-/c:v:0", "opt.txt"]),
        ("stream suffix", ["-metadata:s:a:0", "title=a:b", "output.wav"]),
        ("empty stream suffix", ["-c:", "copy", "output.wav"]),
        ("punctuation", ["-f:", "s16le", "--", "-:a"]),
        ("exit no argument", ["-h"]), ("exit optional argument", ["-h", "encoder=png"]),
        ("exit consumes apparent flag", ["-h", "-y"]), ("argument is marker", ["-f", "--", "-i"]),
    ]
    media = [
        ("file to stdout", file + sink, [], 1),
        ("stdin", [*fmt, "-i", "pipe:0", *sink], [], 1),
        ("two independent outputs", file + ["-map", "0:a", "-f", "s16le", "one.raw",
                                            "-map", "0:a", "-f", "s16le", "two.raw"], ["one.raw", "two.raw"], 0),
        ("two independent inputs", file + [*fmt, "-i", "b.raw", "-map", "1:a", "-f", "s16le", "-"], [], 2),
        ("literal output", file + ["-f", "s16le", "--", "-literal"], ["-literal"], 0),
        ("file option value", ["-/f", "opt.txt", "-ar", "8000", "-ac", "1", "-i", "a.raw", *sink], [], 1),
    ]
    records = []
    with tempfile.TemporaryDirectory() as tmp:
        folders = [Path(tmp) / name for name in ("stock", "vive")]
        for folder in folders:
            folder.mkdir()
            (folder / "a.raw").write_bytes(raw)
            (folder / "b.raw").write_bytes(raw[::-1])
            (folder / "opt.txt").write_text("s16le")
        for label, args, outputs, payload in [
            *((label, args, [], None) for label, args in cases), *media,
        ]:
            pairs = [invoke(binary, args, cwd, raw) for binary, cwd in zip((stock, checked), folders)]
            (status, trace, data), (actual, alternative, output) = pairs
            if (status, trace) != (actual, alternative):
                raise AssertionError((label, status, actual, trace, alternative))
            if payload is not None:
                assert status == 0, (label, trace)
                assert data == output == (raw if payload == 1 else raw[::-1] if payload == 2 else b""), label
                for path in outputs:
                    assert (folders[0] / path).read_bytes() == (folders[1] / path).read_bytes() == raw, (label, path)
            records.append({"case": label, "argv": args, "exit": status, "trace_bytes": len(trace),
                            "stdout_media_bytes": len(output) if payload is not None else None,
                            "file_bytes": {path: (folders[0] / path).stat().st_size for path in outputs}})
        mutation = None
        if mutant:
            example = ["--", "-missing"]
            base = invoke(stock, example, folders[0])[1]
            changed = invoke(mutant, example, folders[1])[1]
            assert base != changed and b"Unrecognized option 'missing'" in changed, (base, changed)
            mutation = {"argv": example, "stock_trace": base.decode(), "changed_trace": changed.decode()}
        failures = []
        if allocation:
            for name, args in (("add_opt", ["-loglevel", "debug"]), ("finish_group", ["-", "-loglevel", "debug"])):
                a, b = [invoke(binary, args, cwd, prefix=()) for binary, cwd in zip(allocation, folders)]
                assert a == b and a[0] == (-errno.ENOMEM & 255) and b"Cannot allocate memory" in a[1], (name, a, b)
                failures.append({"native_callee": name, "argv": args, "exit": a[0], "trace": a[1].decode()})
        applied = application(stock, checked, folders, raw, scope_mutant)
    return {"ffmpeg": "8.1.1", "upstream": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1",
            "argv_groups": len(cases), "media_commands": len(media),
            "application": applied,
            "changed_checked_marker": mutation, "native_allocation_failures": failures, "cases": records}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--checked", type=Path, required=True)
    p.add_argument("--mutant", type=Path)
    p.add_argument("--scope-mutant", type=Path)
    p.add_argument("--allocation-controls", type=Path, nargs=2, metavar=("STOCK", "CHECKED"))
    p.add_argument("--report", type=Path, required=True)
    args = p.parse_args()
    result = check(args.stock.resolve(), args.checked.resolve(), args.mutant.resolve() if args.mutant else None,
                   [p.resolve() for p in args.allocation_controls] if args.allocation_controls else None,
                   args.scope_mutant.resolve() if args.scope_mutant else None)
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result["argv_groups"], "argument cases,", result["media_commands"], "media commands, and",
          len(result["application"]["cases"]), "option group applications matched")
