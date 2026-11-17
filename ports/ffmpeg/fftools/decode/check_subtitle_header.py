"""Verify native and checked ASS header ownership with the release backport enabled."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[1] / "upstream")]
from qualify import compile_command
from source_overlay import apply_source_patch


def compile_unit(stock, unit, source, obj, flags):
    original = "src/fftools/" + unit + ".c"
    cmd = compile_command(stock, original, "fftools/" + unit + ".o")
    cmd[cmd.index(original)] = str(source)
    cmd[1:1] = flags
    for key, value in [("-o", obj), ("-MF", obj.with_suffix(".d")), ("-MT", obj)]:
        cmd[cmd.index(key) + 1] = str(value)
    subprocess.run(cmd, cwd=stock, check=True)


def check(stock, checked):
    source = (stock / "src").resolve()
    backport = HERE.parents[1] / "upstream/subtitle-decoder-header.patch"
    checked_patch = HERE / "ffmpeg.patch"
    modes = [("native", (backport,), True), ("checked", (checked_patch, backport), True),
             ("borrowed", (checked_patch,), False)]
    rows, baseline = [], None
    with tempfile.TemporaryDirectory(prefix="decoder-header-") as temporary:
        work = Path(temporary)
        (work / "entry.h").write_text("int subtitle_fixture_cli_main(int, char **);\n")
        incl = "-I" + str(source / "fftools")
        compile_unit(stock, "ffmpeg", source / "fftools/ffmpeg.c", work / "main.o",
                     [incl, "-include", str(work / "entry.h"), "-Dmain=subtitle_fixture_cli_main"])
        source_ass = (b"[Script Info]\nScriptType: v4.00+\nTitle: subtitle header lifetime\n"
                      b"[V4+ Styles]\nFormat: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding\n"
                      b"Style: NativeProbe,Arial,18,&H00FFFFFF,&H000000FF,&H00000000,&H00000000,0,0,0,0,100,100,0,0,1,1,0,2,10,10,10,1\n"
                      b"[Events]\nFormat: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text\n"
                      b"Dialogue: 0,0:00:00.00,0:00:01.00,NativeProbe,,0,0,0,,header payload\n")
        env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(work))
        for name, patches, owned in modes:
            tree = work / name
            (tree / "fftools").mkdir(parents=True)
            for file in ("ffmpeg.h", "ffmpeg_dec.c"):
                shutil.copyfile(source / "fftools" / file, tree / "fftools" / file)
            for patch in patches:
                apply_source_patch(source, tree, patch, env)
            flags = ["-I" + str(checked / "link"), incl,
                     f'-DTARGET_DECODER_SOURCE="{tree / "fftools/ffmpeg_dec.c"}"']
            compile_unit(stock, "ffmpeg_dec", HERE / "subtitle_header_fixture.c", tree / "probe.o", flags)
            link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
            link[link.index("fftools/ffmpeg.o")] = str(work / "main.o")
            link[link.index("fftools/ffmpeg_dec.o")] = str(tree / "probe.o")
            if checked_patch in patches:
                end = max(i for i, arg in enumerate(link) if arg.endswith(".o")) + 1
                link.insert(end, str(checked / "link/libvive_ffmpeg_decode.a"))
            exe = tree / "ffmpeg"
            link[link.index("-o") + 1] = str(exe)
            subprocess.run(link, cwd=stock, check=True)
            result = subprocess.run([exe, "--header-fixture", str(int(owned))], capture_output=True)
            if result.returncode:
                raise RuntimeError((name, result.returncode, result.stderr.decode(errors="replace")))
            observations = result.stdout.decode().splitlines()
            assert len(observations) == 1 + int(owned), (name, observations)
            row = dict(mode=name, probe_exit=result.returncode, observations=observations)
            if owned:
                (tree / "input.ass").write_bytes(source_ass)
                cli = subprocess.run([exe, "-nostdin", "-v", "error", "-y", "-i", "input.ass", "-c:s", "ass",
                                      "-bitexact", "out.ass"], cwd=tree, capture_output=True)
                if cli.returncode:
                    raise RuntimeError((name, cli.returncode, cli.stderr.decode(errors="replace")))
                output = (tree / "out.ass").read_bytes()
                assert b"Style: NativeProbe," in output and b"header payload" in output
                if baseline is None:
                    baseline = output
                else:
                    assert output == baseline
                row.update(cli_exit=cli.returncode, cli_bytes=len(output))
            rows.append(row)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("checked_build", type=Path)
    opts = parser.parse_args()
    print(json.dumps(check(opts.stock_build.resolve(), opts.checked_build.resolve()), indent=2))
