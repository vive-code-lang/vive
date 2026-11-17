"""Check direct H.264 decoder transitions and optional public seek/replay inputs."""
import argparse
from filecmp import cmp
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def check(build, samples):
    stock, vive = build / "stock", build / "vive"
    make = ["make", "-f", "Makefile", "-f", HERE / "seek.mk"]
    probes = [f"avc-{family}-test" for family in ("aux", "output", "lifecycle", "nals")]
    archive = build / "link/libvive_avc_decoder.a"
    subprocess.run([*make, f"AVC_DECODER_ARCHIVE={archive}", *probes], cwd=stock, check=True)
    for probe in probes:
        subprocess.run([stock / probe], check=True)
    if samples:
        for directory in (stock, vive):
            subprocess.run([*make, "avc-seek-client"], cwd=directory, check=True)
    with tempfile.TemporaryDirectory() as temp:
        for sample in samples:
            for threads in ("1", "3"):
                observations = []
                for directory in (stock, vive):
                    trace = Path(temp) / f"{sample.name}-{threads}-{directory.name}"
                    with trace.open("wb") as output:
                        subprocess.run([directory / "avc-seek-client", sample, threads], stdout=output, check=True)
                    observations.append(trace)
                if not cmp(*observations, shallow=False):
                    raise ValueError(f"{threads}-thread decode after seek differs for {sample}")
                with observations[0].open() as output:
                    counts = [line.strip() for line in output if line.endswith(" frames\n")]
                print(f"{sample.name} ({threads} threads): {', '.join(counts)} in the three playback epochs")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path)
    p.add_argument("samples", type=Path, nargs="*")
    args = p.parse_args()
    check(args.build.resolve(), [f.resolve() for f in args.samples])
