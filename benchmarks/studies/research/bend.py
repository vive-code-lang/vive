"""Third-party erasure and artifact control from the original pinned Bend study."""

import json
import os
from pathlib import Path
import platform
import subprocess

from .common import ROOT

PIN = "9d514f3bb0d77524fcaa652645c902e4524eb838"


def run(out, args):
    checkout = (args.bend_checkout or ROOT / ".research-cache/bend").resolve()
    if not (checkout / "bend2/bend.ts").is_file():
        raise ValueError(f"Supply the Bend checkout at {PIN} using --bend-checkout")
    if subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip() != PIN:
        raise ValueError(f"The Bend study requires revision {PIN}")
    if subprocess.check_output(["git", "-C", checkout, "status", "--porcelain", "--", "bend2"], text=True):
        raise ValueError("The pinned Bend compiler has local changes")
    original = ROOT / "experiments/bend-study"
    cases = json.loads((original / "cases.json").read_text())["cases"]
    rows = []
    for case in cases:
        if case["id"] not in ("scalar", "erased_proof", "affine_discard"):
            continue
        name = case["id"]
        path, prefix = out / (name + ".bend"), out / name
        path.write_text(case["source"])
        env = {**os.environ, "BEND_LIB": str(out / "packages")}
        receipt = subprocess.check_output(["node", "--experimental-strip-types", original / "probe.mjs",
                                          checkout, path, prefix], env=env, text=True)
        generated = json.loads(receipt)
        if generated["interpreter"] != case["interpreter"]:
            raise ValueError(f"incorrect interpreter output for {name}")
        if subprocess.check_output(["node", prefix.with_suffix(".js")], text=True) != case["native_stdout"]:
            raise ValueError(f"incorrect JavaScript output for {name}")
        c = prefix.with_suffix(".c")
        binary = prefix.with_suffix(".elf")
        link = ["-Wl,--gc-sections", "-s"] if platform.system() == "Linux" else ["-Wl,-dead_strip"]
        subprocess.run(["clang", "-std=c11", "-Oz", "-ffunction-sections", "-fdata-sections",
                        *link, c, "-lpthread", "-lm", "-o", binary], check=True)
        actual = subprocess.check_output([binary, "+RTS", "--threads", "1", "--gpu", "off"], text=True)
        if actual != case["native_stdout"]:
            raise ValueError(f"incorrect compiled output for {name}")
        rows.append(dict(case=name, c_bytes=c.stat().st_size, js_bytes=generated["js_bytes"],
                         file_bytes=binary.stat().st_size,
                         identical_generated_c_to_scalar=c.read_bytes() == (out / "scalar.c").read_bytes()))
    return dict(upstream_revision=PIN, profile="ELF Oz-section-gc" if platform.system() == "Linux" else "Mach-O smoke",
                cases=rows)
