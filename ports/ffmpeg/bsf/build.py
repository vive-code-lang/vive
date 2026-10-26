"""Build the checked packet filters used by upstream FFmpeg."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"
ENTRIES = ("bsf_chomp", "bsf_prefix", "bsf_prepend")


def library(directory, native, cc):
    objects = []
    for name in ENTRIES:
        source = directory / (name + ".c")
        with source.open("w") as output:
            subprocess.run([native, "export", HERE / "packet.vive", name, "vive_" + name],
                           stdout=output, check=True)
        obj = source.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", CORE / "runtime",
                        "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", directory / "libvive_bsf.a", *objects], check=True)
