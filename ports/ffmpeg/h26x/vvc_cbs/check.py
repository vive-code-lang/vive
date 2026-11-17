"""Compare VVC CBS unit reads, writes and ownership with FFmpeg's registry and FATE."""
import argparse
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.cbs.check import remux
from h26x.vvc_cbs.build import ROOTS
from h26x.vvc_parser.check import fate_targets
from qoi_upstream_check import link_line

SOURCE = Path("libavcodec/cbs_h266.c")


def program(build, directory, cc, *, injected=False, corrected=False):
    tmp = directory
    obj = tmp / "client.o"
    subprocess.run([cc, "-O2", "-std=c11", "-I", build, "-I", build / "src", "-c",
                    HERE / "client.c", "-o", obj], check=True)
    cmd = [x for x in link_line(build) if not x.endswith(".o")]
    extras = []
    if injected or corrected:
        src = build / "src"
        unit = src / SOURCE
        if corrected:
            overlay = tmp / "control-src"
            unit = overlay / SOURCE
            unit.parent.mkdir(parents=True, exist_ok=True)
            unit.write_bytes((src / SOURCE).read_bytes())
            subprocess.run(["git", "apply", HERE / "native-picture-owner.patch"], cwd=overlay,
                           env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tmp)}, check=True)
        options = ["-Dav_buffer_ref=probe_slice_data_ref"] if injected else []
        copy = tmp / ("buffer-refusal.o" if injected else "native-fix.o")
        # Use the registered target's include paths, config and ABI flags.
        target = "libavcodec/cbs_h266.o"
        candidates = (str(Path("src") / SOURCE), str(src.resolve() / SOURCE), str(unit))
        for dependency in candidates:
            lines = subprocess.check_output(["make", "-snW", dependency, "V=1", target],
                                            cwd=build, text=True).splitlines()
            invocations = [shlex.split(line) for line in lines if f" -o {target} " in line]
            if invocations:
                break
        compile_cmd, = invocations
        compile_cmd[compile_cmd.index("-o") + 1] = str(copy)
        if "-MF" in compile_cmd:
            compile_cmd[compile_cmd.index("-MF") + 1] = str(tmp / "recompiled.d")
        arg = next(i for i, word in enumerate(compile_cmd) if word.endswith(str(SOURCE)))
        compile_cmd[arg] = str(unit)
        compile_cmd[1:1] = [*options, "-I", str(src / "libavcodec")]
        subprocess.run(compile_cmd, cwd=build, check=True)
        extras.append(copy)
    exe = tmp / ("client-" + build.name + ("-refusal" if injected else "-control" if corrected else ""))
    cmd[1:1] = [obj, *extras]
    cmd[cmd.index("-o") + 1] = exe
    subprocess.run(cmd, cwd=build, check=True)
    return exe


def nals(stream):
    return [b"\0\0\1" + x for x in re.split(rb"\x00\x00+\x01", stream)[1:] if x]


def tape(units):
    return b"".join(struct.pack(">I", len(x)) + x for x in units)


def compare(programs, mode, packets, controls=None):
    controls = controls or [0] * len(programs)
    outputs = []
    # The ownership probe can exit at the first picture. Give it a rewindable
    # input file so it can flush observations without draining the rest.
    with tempfile.TemporaryFile() as inp:
        inp.write(tape(packets))
        for exe, fixed in zip(programs, controls, strict=True):
            inp.seek(0)
            outputs.append(subprocess.check_output([exe, mode, str(fixed)], stdin=inp))
    if not outputs[0] or any(x != outputs[0] for x in outputs):
        raise ValueError(f"{mode} VVC CBS histories differ")
    return outputs[0]


def check(stock, checked, samples, cc):
    for build, active in ((stock, False), (checked, True)):
        undefined = subprocess.check_output(["nm", "-u", build / SOURCE.with_suffix(".o")], text=True)
        actual = {s.lstrip("_") for s in undefined.split() if s.lstrip("_").startswith("vive_vvcs_")}
        if actual != ({"vive_" + r for r in ROOTS} if active else set()):
            raise ValueError(f"unexpected VVC CBS roots: {actual}")
    names = ("vvc/Hierarchical.bit", "vvc/vvc_frames_with_ltr.vvc", "vvc/frame-packing-not-output.vvc",
             "vvc-conformance/OPI_B_3.bit", "vvc-conformance/DCI_A_3.bit", "vvc-conformance/VPS_A_3.bit",
             "vvc-conformance/STILL_B_1.bit", "vvc-conformance/AUD_A_3.bit")
    streams = [nals((samples / name).read_bytes()) for name in names]
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        clients = [program(b, tmp, cc) for b in (stock, checked)]
        total = sum(len(units) for units in streams)
        for name, units in zip(names, streams, strict=True):
            compare(clients, "units", units)
        corrupt = [part for u in streams[1][:25] for part in (u, u[:5], u[:7], u[:len(u)//2])]
        corrupt += [b"\0\0\1" + bytes((0, 8 * kind + 1, 0x80)) for kind in range(32)]
        compare(clients, "malformed", corrupt)
        for u in streams[2]:
            if u[4] >> 3 == 17:
                compare(clients, "malformed", [*streams[2][:5], u[:4] + bytes((18 << 3 | u[4] & 7,)) + u[5:]])
                break
        compare(clients, "parameter", streams[0])
        control = program(stock, tmp, cc, corrected=True)
        compare([*clients, control], "owner", streams[1], [0, 1, 1])
        refusal = [program(b, tmp, cc, injected=True) for b in (stock, checked)]
        compare(refusal, "refuse", streams[1])
        print(f"{total} authentic NALs in {len(names)} streams, {len(corrupt)} malformed/truncated inputs, "
              "SPS dependency invalidation and failed slice-data retention match")
        print("Surface and corrected native keep the promoted picture header and clear its view on flush")
        targets = list(fate_targets(stock / "src", samples))
        for label, b in (("stock", stock), ("checked", checked)):
            work = tmp / label
            reports = work / "tests/data/fate"
            reports.mkdir(parents=True)
            for name, options in targets:
                command = shlex.join(["framecrc", *map(str, options)])
                subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + name, samples, "",
                                b, command], cwd=work, check=True)
                if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                    raise ValueError("missing VVC FATE result " + name)
        print(f"{len(targets)} official VVC decoded frame references match in both builds")
    sample = samples / names[0]
    a, b = [remux(d / "ffmpeg", "vvc", sample, "vvc_metadata=aud=insert")[0] for d in (stock, checked)]
    if not a or a != b or a == remux(stock / "ffmpeg", "vvc", sample, None)[0]:
        raise ValueError("registered VVC metadata rewrite differs")
    traces = [remux(d / "ffmpeg", "vvc", sample, "trace_headers", trace=True) for d in (stock, checked)]
    if traces[0] != traces[1] or not traces[0][1]:
        raise ValueError("VVC trace_headers differs")
    print(f"{len(a)} rewritten VVC bytes and {len(traces[0][1])} trace records match")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for p in ("stock", "checked", "samples"):
        cli.add_argument(p, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
