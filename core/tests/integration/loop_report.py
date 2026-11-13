"""Inspect a specialized C worker and safe Rust export through their actual roots."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CORE.parent))
from benchmarks.cases.ports.ffmpeg.video.sobel_rows.source import write_source as sobel_source
BIN = CORE / ".lake/build/bin"
PCM = CORE.parent / "benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive"
HOSTS = CORE / "tests/integration/checked_optimizer/hosts.vive"
DUAL = CORE / "bench/hash-bound/dual.vive"
TRANSFERS = CORE / "tests/integration/ordered_loops/transfers.vive"
PLANAR = CORE.parent / "benchmarks/cases/ports/ffmpeg/swscale/video_swscale_planar/band.vive"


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

    studies = CORE.parent / "benchmarks/studies"
    for path, proc, kind in [
        (studies / "surface/crc32/bit_steps.vive", "update_bits", "linearFold"),
        (studies / "core/scoped_history/records/source/root_partial.vive", "root_partial", "record"),
    ]:
        status, data = report(binary, path, proc, proc, "c")
        assert status == 0
        offer, = [o for profile in data["profiles"] for o in profile["plan"]["offers"]
                  if o["kind"] == kind and o["disposition"] == "selected"]
        assert offer["readView"] and offer["publishes"]
        assert offer["fallback"] == {"mode": "scalar", "entry": offer["entry"]}
        if kind == "linearFold":
            assert offer["exit"]["mode"] == "complete"
        else:
            assert offer["shortRow"] == offer["fallback"]

    with TemporaryDirectory() as tmp:
        status, sobel = report(binary, sobel_source(CORE.parent, Path(tmp)), "sobel_icl", "sobel_row", "c")
    assert status == 0
    status, planar = report(binary, PLANAR, "planar_band", "planar_direct", "c")
    assert status == 0
    for worker in (sobel, planar):
        assert any(o["kind"] == "lanes" and o["disposition"] == "selected"
                   for profile in worker["profiles"] for o in profile["plan"]["offers"])

    # An effectful call in the inner loop keeps the shared-span execution path.
    status, spans = report(binary, TRANSFERS, "observe_spans", "shared_spans", "c")
    assert status == 0
    preflights = [(p, o["preflight"]) for p in spans["profiles"] for o in p["plan"]["offers"]
                  if o["kind"] == "span" and o["disposition"] == "selected"]
    assert preflights
    for profile, preflight in preflights:
        region = next(r for r in profile["plan"]["regions"] if r["header"] == preflight["entry"])
        sites = preflight["sites"]
        assert sorted((s["view"], s["access"], s["width"]) for s in sites) == [
            ("dst", "write", 1), ("src", "read", 1)]
        assert all(s["edges"][1] in region["exits"] and s["edges"][0]["edge"] == f"^{s['pc']}.ok" for s in sites)
        ordinary = {f["pc"]: f["ordinary"] for f in profile["baseAccessFacts"]}
        assert {s["pc"] for s in sites} == {s["pc"] for s in region["facts"]["spans"] if not ordinary[s["pc"]]}

    instance = "policy_find<word,word,RotateBuilder>"
    status, dual = report(binary, DUAL, "simultaneous_history", instance, "c")
    assert status == 0 and {p["source"] for p in dual["profiles"]} == {instance}
    assert {i["typeArguments"][-1] for i in dual["sourceInstances"] if i["source"] == "policy_find"} == {
        "RotateBuilder", "ConstantBuilder"}

    status, scan = report(binary, HOSTS, "scan_status", "scan_status", "c")
    assert status == 0 and scan["profiles"][0]["plan"]["regions"]
    status, missing = report(binary, HOSTS, "scan_status", "guarded", "c")
    assert status and missing["status"] == "missing-instance"
    assert "guarded" not in missing["preparedInstances"]

    print("Loop reports followed the native export roots, selections and admission.")


if __name__ == "__main__":
    main()
