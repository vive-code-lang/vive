"""Place the last byte of the real DQT/DHT reader's input against an inaccessible page."""
import argparse
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.annexb_build import SAN
from upstream.avclient import client_link


def inspect(product, exe, checked, sanitize):
    link = client_link(product)
    link[link.index("ffprobe_g")] = str(exe)
    link[1:1] = [*(SAN if sanitize else ()), "-I.", "-Isrc", str(HERE/"guard.c")]
    subprocess.run(link, cwd=product, check=True)
    rows = []
    for marker in ("quant", "huffman"):
        for size in range(4):
            p = subprocess.run([exe, marker, str(size)], capture_output=True, text=True)
            if size < 2 and not checked:
                assert p.returncode == -signal.SIGSEGV
            else:
                assert p.returncode == 0
                refused = size < 2 or (marker == "huffman" and size == 3)
                assert p.stdout.strip() == f"{-1094995529 if refused else 0} {min(size, 2)}"
            rows.append(dict(marker=marker, size=size, status=p.returncode,
                             output=p.stdout.strip(), log=p.stderr.strip()))
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "work"):
        p.add_argument("--"+arg, type=Path, required=True)
    p.add_argument("--sanitize", action="store_true", help="instrument the selected client")
    a = p.parse_args()
    a.work.mkdir(parents=True, exist_ok=True)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    result = {name: inspect(build.resolve(), (a.work/name).resolve(), name=="checked",
                            name=="checked" and a.sanitize)
              for name, build in (("stock", a.stock), ("checked", a.checked))}
    (a.work/"guard.json").write_text(json.dumps(result, indent=2)+"\n")
    print("4 original guard-page faults, 4 bounded refusals, 8 two/three-byte controls")
