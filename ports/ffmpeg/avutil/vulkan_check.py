"""Build private avutil Vulkan clients with each FFmpeg build's configured headers and flags."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def compile_client(source, build, work, *, object_name="libavutil/vulkan", ldflags=()):
    work.mkdir(parents=True, exist_ok=True)
    target = object_name + ".c"
    lines = subprocess.check_output(["make", "-snW", "src/" + target, "V=1",
                                     object_name + ".o"], cwd=build, text=True).splitlines()
    command, = [shlex.split(line) for line in lines if " -c " in line and target in line]
    obj = work / "client.o"
    command[command.index("-o") + 1] = obj
    command[next(i for i, v in enumerate(command) if str(v).endswith(target))] = source
    if "-MF" in command:
        command[command.index("-MF") + 1] = work / "client.d"
    subprocess.run(command, cwd=build, check=True)
    exe = work / "client"
    link = client_link(build)
    link[link.index("-o") + 1] = exe
    link[1:1] = [obj, *ldflags]
    subprocess.run(link, cwd=build, check=True)
    return exe


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("clients", nargs="+", type=Path)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--vive", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    args = parser.parse_args()
    for client in args.clients:
        captures = []
        for label, build in (("stock", args.stock), ("vive", args.vive)):
            work = args.work.resolve() / client.stem / label
            exe = compile_client(client.resolve(), build.resolve(), work)
            result = subprocess.run([exe], capture_output=True)
            (work / "stdout.bin").write_bytes(result.stdout)
            (work / "stderr.log").write_bytes(result.stderr)
            result.check_returncode()
            captures.append(result.stdout)
        if captures[0] != captures[1]:
            raise SystemExit(f"different output from {client}")
        print(f"Matched {len(captures[0])} bytes from {client.name}.")
