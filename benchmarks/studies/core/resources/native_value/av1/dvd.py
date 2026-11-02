"""Build the two release dependencies for FFmpeg's DVD profile."""
import os
from pathlib import Path
import shutil
import subprocess
import urllib.request


def prefix(args):
    if args.dvd_prefix:
        return args.dvd_prefix
    root = args.cache / "dvd-dependencies"
    dest = root / "prefix"
    if (dest / "lib/pkgconfig/dvdnav.pc").is_file():
        return dest
    root.mkdir(parents=True, exist_ok=True)
    env = os.environ | {"CC": args.cc, "PKG_CONFIG_PATH": str(dest / "lib/pkgconfig")}
    for name, version in (("libdvdread", "6.1.3"), ("libdvdnav", "6.1.1")):
        tar = root / (name + ".tar.bz2")
        if not tar.exists():
            url = f"https://archive.ubuntu.com/ubuntu/pool/universe/libd/{name}/{name}_{version}.orig.tar.bz2"
            with urllib.request.urlopen(url) as source, tar.open("wb") as out:
                shutil.copyfileobj(source, out)
        tree = root / name
        tree.mkdir(exist_ok=True)
        subprocess.run(["tar", "-xf", tar, "--strip-components=1", "-C", tree], check=True)
        with (root / (name + ".log")).open("w") as log:
            for argv in ([tree / "configure", "--prefix=" + str(dest)], ["make", "-j" + str(args.jobs)], ["make", "install"]):
                subprocess.run(argv, cwd=tree, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    return dest
