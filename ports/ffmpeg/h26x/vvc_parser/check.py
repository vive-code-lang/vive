"""Qualify the registered VVC parser against stock packet histories and FFmpeg's FATE references."""
import argparse
import io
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
sys.path.insert(0, str(PORT / "upstream"))
from qoi_upstream_check import link_line


def packets(output):
    reader = io.BytesIO(output)
    while line := reader.readline():
        fields = list(map(int, line.split()))
        if len(fields) != 19:
            raise ValueError(f"invalid public parser record {line!r}")
        size = fields[2]
        data = reader.read(size)
        if len(data) != size:
            raise ValueError("truncated public parser packet")
        if data:
            yield data


def compare(programs, mode, records):
    # The parser emits packets while it reads the next input.
    with tempfile.TemporaryFile() as tape:
        for value in records:
            tape.write(struct.pack(">I", len(value)))
            tape.write(value)
        results = []
        for program in programs:
            tape.seek(0)
            results.append(subprocess.check_output([program, mode], stdin=tape))
    a, b = results
    if a != b:
        at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{mode} output differs at byte {at} for {len(records)} submitted buffers")
    return list(packets(a))


def fate_targets(source, samples):
    makefile = (source / "tests/fate/vvc.mak").read_text()
    for depth, layout in (("8BIT", None), ("10BIT", "yuv420p10le"),
                          ("422_10BIT", "yuv422p10le"), ("444_10BIT", "yuv444p10le")):
        block = re.search(r"^VVC_SAMPLES_" + depth + r"\s*=([^\n]*(?:\n[ \t]+[^\n]*)*)", makefile, re.M)
        for name in block[1].replace("\\", " ").split():
            opts = ["-c:v", "vvc", "-i", samples / "vvc-conformance" / (name + ".bit")]
            if layout:
                opts += ["-pix_fmt", layout, "-vf", "scale"]
            yield "vvc-conformance-" + name, opts
    for name, filename, mapped in (("vvc-output-ref", "Hierarchical.bit", False),
                                   ("vvc-frames-with-ltr", "vvc_frames_with_ltr.vvc", True),
                                   ("vvc-wpp-single-slice-pic", "wpp-single-slice-pic.vvc", True)):
        opts = ["-c:v", "vvc", "-i", samples / "vvc" / filename]
        yield name, opts + (["-pix_fmt", "yuv420p10le", "-vf", "scale"] if mapped else [])


def run(build, library, native, samples, cc, registered=None):
    source = (build / "src").resolve()
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        relative = Path("libavcodec/vvc_parser.c")
        overlay = tmp / "src"
        (overlay / relative).parent.mkdir(parents=True)
        (overlay / relative).write_bytes((source / relative).read_bytes())
        subprocess.run(["git", "apply", "--include=" + str(relative), HERE / "ffmpeg.patch"],
                       cwd=overlay, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tmp)}, check=True)
        flags = ["-O2", "-std=c11", "-I", build, "-I", source, "-I", source / "libavcodec"]
        checked = ["-DCONFIG_LIBVIVE_VVC_PARSER=1", "-I", overlay, "-I", HERE, *flags]
        link = link_line(build)

        def compile(src, obj, options):
            subprocess.run([cc, *options, "-c", src, "-o", obj], check=True)

        def executable(output, objects, checked_library=False, is_ffmpeg=False, target=None):
            template = link if target is None else link_line(target)
            args = template.copy() if is_ffmpeg else [x for x in template if not x.endswith(".o")]
            args[args.index("-o") + 1] = output
            args[1:1] = objects
            if checked_library:
                args.append(library)
            subprocess.run(args, cwd=target or build, check=True)

        unit = tmp / "vvc_parser.o"
        compile(overlay / relative, unit, checked)
        for obj in [unit, *([registered / "libavcodec/vvc_parser.o"] if registered else [])]:
            imports = set(subprocess.check_output(["nm", "-u", obj], text=True).split())
            for name in ("vvc_frame_end", "vvc_parser_open", "vvc_parser_close", "vvc_parser"):
                if not {f"vive_{name}", f"_vive_{name}"} & imports:
                    raise ValueError(f"{obj} missing registered Surface entry point {name}")
        detector_source = tmp / "order.c"
        with detector_source.open("wb") as out:
            subprocess.run([native, "export", HERE / "picture.vive", "vvc_access_start",
                            "vive_vvc_probe_order", "--trust-foreign-module", HERE / "picture.vive"],
                           stdout=out, check=True)
        detector = tmp / "order.o"
        compile(detector_source, detector, [*flags, "-I", PORT.parents[1] / "core/runtime"])
        histories = []
        for label, options, extra in (("stock", flags, []), ("checked", checked, [detector])):
            probe = tmp / (label + "-order")
            obj = probe.with_suffix(".o")
            compile(HERE / "order_probe.c", obj, options)
            executable(probe, [obj, *extra], bool(extra))
            histories.append(subprocess.check_output([probe]))
        if histories[0] != histories[1] or len(histories[0]) != 43008 * 16:
            raise ValueError("access-unit boundary or retained temporal POC differs")
        client = tmp / "client.o"
        compile(HERE / "client.c", client, flags)
        programs = [tmp / "stock-parser", tmp / "checked-parser"]
        executable(programs[0], [client])
        if registered:
            executable(programs[1], [client], target=registered)
        else:
            executable(programs[1], [client, unit], True)
        inputs = [samples / "vvc/Hierarchical.bit", samples / "vvc-conformance/POC_A_1.bit",
                  samples / "vvc-conformance/CROP_B_4.bit", samples / "vvc-conformance/SLICES_A_3.bit",
                  samples / "vvc/vvc_frames_with_ltr.vvc"]
        total_histories = 0
        for path in inputs:
            data = path.read_bytes()
            complete = compare(programs, "stream", [b"", data, b"", b""])
            if not complete:
                raise ValueError(f"{path} produced no pictures")
            compare(programs, "complete", [b"", *complete, b"", b""])
            compare(programs, "stream", [b"", *(data[i:i+257] for i in range(0, len(data), 257)), b"", b""])
            compare(programs, "stream", [b"", *(bytes([x]) for x in data[:127]), data[127:], b"", b""])
            compare(programs, "complete", [b"\x01\xff\x04", data[:5], data[:29], data[8:41], *complete[:2], b""])
            total_histories += 5
        if registered:
            ffmpeg = registered / "ffmpeg"
        else:
            ffmpeg = tmp / "ffmpeg"
            executable(ffmpeg, [unit], True, True)
        targets = list(fate_targets(source, samples))
        for label, program in (("stock", build / "ffmpeg"), ("checked", ffmpeg)):
            cwd = tmp / (label + "-fate")
            reports = cwd / "tests/data/fate"
            reports.mkdir(parents=True)
            for name, opts in targets:
                run = shlex.join(["framecrc", *map(str, opts)])
                subprocess.run([source / "tests/fate-run.sh", "fate-" + name, samples, "",
                                program.parent, run], cwd=cwd, check=True)
                if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                    raise ValueError("incomplete FATE result for " + name)
        print(f"43008 POC histories, {total_histories} public parser histories, {len(targets)} VVC FATE references match")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("library", type=Path)
    cli.add_argument("samples", type=Path)
    cli.add_argument("--native-c", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    cli.add_argument("--registered", type=Path)
    args = cli.parse_args()
    run(args.stock.resolve(), args.library.resolve(), args.native_c.resolve(), args.samples.resolve(), args.cc,
        args.registered and args.registered.resolve())
