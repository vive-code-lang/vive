"""Compare FFmpeg's generic hardware API using deterministic device callback fixtures."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def fixture_registry(source):
    start = source.index("static const HWContextType * const hw_table[] = {")
    end = source.index("\n};", start) + len("\n};")
    return (source[:start] + "extern const HWContextType *const avhw_test_backends[];\n"
            "#define hw_table avhw_test_backends\n" + source[end:])


def transcript(build, fixture, work):
    work.mkdir(parents=True, exist_ok=True)
    src = (build / "src/libavutil/hwcontext.c").resolve()
    local = work / "hwcontext.c"
    local.write_text(fixture_registry(src.read_text()))
    lines = subprocess.check_output(["make", "-snW", "src/libavutil/hwcontext.c", "V=1",
                                     "libavutil/hwcontext.o"], cwd=build, text=True).splitlines()
    compile_line, = [shlex.split(line) for line in lines if " -c " in line and "hwcontext.c" in line]
    obj = work / "hwcontext.o"
    compile_line[compile_line.index("-o") + 1] = obj
    if "-MF" in compile_line:
        compile_line[compile_line.index("-MF") + 1] = work / "hwcontext.d"
    first_source = next(i for i, value in enumerate(compile_line) if str(value).endswith("hwcontext.c"))
    compile_line[first_source] = local
    compile_line[1:1] = ["-iquote", src.parent]
    subprocess.run(compile_line, cwd=build, check=True)
    link = client_link(build)
    exe = work / "client"
    link[link.index("-o") + 1] = exe
    link[1:1] = ["-std=c11", "-I.", "-Isrc", fixture, obj]
    subprocess.run(link, cwd=build, check=True)
    result = subprocess.run([exe], cwd=work, capture_output=True)
    (work / "stdout.bin").write_bytes(result.stdout)
    (work / "stderr.log").write_bytes(result.stderr)
    result.check_returncode()
    return result.stdout


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    fixture = args.fixture.resolve()
    stock = transcript(args.stock.resolve(), fixture, work / "stock")
    vive = transcript(args.vive.resolve(), fixture, work / "vive")
    if stock != vive:
        raise SystemExit(f"different backend transcript for {fixture.name}")
    print(f"Matched {len(vive)} bytes for {fixture.name}.")
