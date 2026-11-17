"""Exercise FFmpeg hardware-device parsing with two controlled driver constructors."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from qualify import compile_command


def compile_unit(stock, unit, source, obj, options):
    filename = f"src/fftools/{unit}.c"
    cc = compile_command(stock, filename, f"fftools/{unit}.o")
    cc[cc.index(filename)] = str(source)
    cc[1:1] = options
    for option, path in [("-MF", obj.with_suffix(".d")), ("-MT", obj), ("-o", obj)]:
        cc[cc.index(option) + 1] = str(path)
    subprocess.run(cc, check=True, cwd=stock)


def check(stock, candidate):
    native = (stock / "src").resolve()
    data = bytes((19 * i + 3) & 255 for i in range(16 * 16 * 3))
    args = ["-nostdin", "-hide_banner", "-loglevel", "error", "-init_hw_device", "cuda=first:memory,mask=17",
            "-init_hw_device", "vulkan=child@first", "-filter_hw_device", "child", "-f", "rawvideo",
            "-pixel_format", "rgb24", "-video_size", "16x16", "-i", "pipe:0", "-vf", "null",
            "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        observations = {}
        reports = []
        for name in ("stock", "candidate"):
            src = native
            includes = ["-I" + str(native / "fftools")]
            link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
            if name == "candidate":
                src = candidate / "source"
                includes[:0] = ["-I" + str(d) for d in [candidate / "link", candidate / "link/include", src]]
                pos = max(i for i, a in enumerate(link) if a.startswith("fftools/") and a.endswith(".o")) + 1
                link[pos:pos] = [str(a) for a in sorted((candidate / "link").glob("*.a"))]
                for i, item in enumerate(link):
                    if (item.startswith("fftools/") and item.endswith(".o") and
                            item not in ("fftools/ffmpeg.o", "fftools/ffmpeg_hw.o") and (candidate / item).exists()):
                        link[i] = str(candidate / item)
            target = src / "fftools/ffmpeg_hw.c"
            main_source = src / "fftools/ffmpeg.c"
            if not main_source.exists():
                main_source = native / "fftools/ffmpeg.c"
            declaration = work / "entry.h"
            declaration.write_text("int hardware_fixture_cli_main(int, char **);\n")
            compile_unit(stock, "ffmpeg", main_source, work / "main.o",
                         [*includes, "-include", str(declaration), "-Dmain=hardware_fixture_cli_main"])
            compile_unit(stock, "ffmpeg_hw", HERE / "device_fixture.c", work / "hardware.o",
                         [*includes, f'-DHARDWARE_SOURCE="{target}"'])
            link[link.index("fftools/ffmpeg.o")] = str(work / "main.o")
            link[link.index("fftools/ffmpeg_hw.o")] = str(work / "hardware.o")
            exe = work / name
            link[link.index("-o") + 1] = str(exe)
            subprocess.run(link, cwd=stock, check=True)
            for case, command, input_data in [("registry", [], b""), ("device-options-cli", args, data)]:
                result = subprocess.run([exe, *command], input=input_data, capture_output=True)
                if result.returncode:
                    raise RuntimeError((case, name, result.returncode, result.stderr[-1300:]))
                state = (result.stdout, result.stderr)
                if name == "stock":
                    observations[case] = state
                if state != observations[case]:
                    raise ValueError((case, name, state))
                report = dict(case=case, binary=name, exit_code=result.returncode)
                if case == "registry":
                    lines = result.stdout.decode().splitlines()
                    assert lines[-1].endswith("devices released, including the retained derived chain")
                    report["driver_calls"] = lines[:-1]
                    report["cleanup"] = lines[-1]
                else:
                    assert result.stdout == data and not result.stderr
                    report["output_bytes"] = len(result.stdout)
                reports.append(report)
        return reports


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("candidate_build", type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.stock_build.resolve(), args.candidate_build.resolve()), indent=2))
