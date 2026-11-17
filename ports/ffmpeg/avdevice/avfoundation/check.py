"""Feed generated CMBlockBuffer/CVPixelBuffer samples to the registered AVFoundation reader."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build, stem):
    binary = stem
    source = stem.with_suffix(".m")
    unit = build / "src/libavdevice/avfoundation.m"
    source.write_text(f'#include "{unit.resolve()}"\n#include "{HERE / "inject.m"}"\n')
    cmd = client_link(build)
    # The injected copy needs the provider include paths used by the normal
    # avfoundation.o compilation, including other selected device features.
    from shlex import split
    import re
    configure = subprocess.check_output([build / "ffprobe", "-version"], text=True)
    args = split(re.search(r"^configuration: (.*)$", configure, re.M)[1])
    includes = [flag for item in args if item.startswith("--extra-cflags=")
                for flag in split(item.split("=",1)[1]) if flag.startswith("-I")]
    cmd[1:1] = includes
    cmd[cmd.index("ffprobe_g")] = str(binary)
    cmd[1:1] = [str(source), str(HERE / "frames.m"), "-I" + str(build), "-I" + str(build / "src"), "-I" + str(HERE)]
    subprocess.run(cmd, cwd=build, check=True)


def check(stock, vive):
    with tempfile.TemporaryDirectory() as td:
        paths = [Path(td) / n for n in ("stock", "vive")]
        for build, p in zip((stock, vive),paths):
            client(build,p)
        baseline, checked = [subprocess.check_output([p, "paired"], text=True) for p in paths]
        assert baseline == checked, (baseline,checked)
        print(checked,end="")
        subprocess.run([paths[1],"extended"],check=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,required=True)
    p.add_argument("--vive",type=Path,required=True)
    a=p.parse_args()
    check(a.stock.resolve(),a.vive.resolve())
