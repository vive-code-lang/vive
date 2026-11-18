"""Compare actual PHM packets and visible decoded planes, including every half encoding."""
import argparse
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory


def observe(build, link, cc, binary):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    libraries = ("avcodec", "swresample", "avutil")
    command = [cc, "-O2", "-std=c11", "-I", build, "-I", (build / "src").resolve(),
               Path(__file__).with_name("codec_probe.c")]
    if link:
        command.extend(("-I", link, "-L", link))
    for name in libraries:
        archive = build / ("lib" + name) / ("lib" + name + ".a")
        if archive.exists():
            command.append(archive)
    for name in libraries:
        command.extend(shlex.split(config.get("EXTRALIBS-" + name, "")))
    subprocess.run([*command, "-lm", "-o", binary], check=True)
    return subprocess.check_output([binary])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    with TemporaryDirectory(prefix="sws-phm-") as tmp:
        stock = observe(a.stock, None, a.cc, Path(tmp) / "stock")
        candidate = observe(a.vive, a.link, a.cc, Path(tmp) / "vive")
    if stock != candidate:
        raise ValueError("PHM packet or visible decoded bytes differed")
    print(f"16 PHM cases matched {len(stock)} encoded and decoded bytes")
