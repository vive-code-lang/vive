"""Inspect a specialized C worker and safe Rust export through their actual roots."""
import argparse
import json
from pathlib import Path
import subprocess

CORE = Path(__file__).resolve().parents[2]
BIN = CORE / ".lake/build/bin"
PCM = CORE.parent / "benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive"
HOSTS = CORE / "tests/integration/checked_optimizer/hosts.vive"
DUAL = CORE / "bench/hash-bound/dual.vive"


def report(binary, source, root, instance, target):
    run = subprocess.run([binary / "vive", "loops", source, root, "--proc", instance,
                          "--target", target, "--json"], capture_output=True, text=True)
    return run.returncode, json.loads(run.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=BIN)
    binary = parser.parse_args().bin_dir
    status, pcm = report(binary, PCM, "pcm_packet", "pcm_16_ll", "c")
    assert status == 0 and "pcm_packet" in pcm["preparedInstances"]
    workers = [profile["plan"] for profile in pcm["profiles"]]
    assert workers and all(p["source"] == "pcm_16_ll" for p in pcm["profiles"])
    aliases = {s["symbol"]: s["source"] for s in pcm["sourceInstances"]}
    assert all(aliases[w["instance"]] == "pcm_16_ll" for w in workers)
    assert any(o["disposition"] == "selected" for w in workers for o in w["offers"])

    instance = "policy_find<word,word,RotateBuilder>"
    status, dual = report(binary, DUAL, "simultaneous_history", instance, "c")
    assert status == 0 and {p["source"] for p in dual["profiles"]} == {instance}
    assert {i["typeArguments"][-1] for i in dual["sourceInstances"] if i["source"] == "policy_find"} == {
        "RotateBuilder", "ConstantBuilder"}

    status, scan = report(binary, HOSTS, "scan_status", "scan_status", "rust")
    assert status == 0 and scan["profiles"][0]["plan"]["regions"]
    status, missing = report(binary, HOSTS, "scan_status", "guarded", "rust")
    assert status and missing["status"] == "missing-instance"
    assert "guarded" not in missing["preparedInstances"]

    ordinary = subprocess.run([binary / "nativeRust", "export", PCM, "pcm_packet"],
                              capture_output=True, text=True)
    status, refused = report(binary, PCM, "pcm_packet", "pcm_16_ll", "rust")
    assert ordinary.returncode and status and refused["status"] == "export-error"
    assert refused["diagnostic"] in ordinary.stderr
    print("Loop reports followed C and Rust export roots, selections and admission.")


if __name__ == "__main__":
    main()
