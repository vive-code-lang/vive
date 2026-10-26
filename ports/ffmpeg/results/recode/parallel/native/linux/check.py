"""Recode while another writer replaces the output name after its first actual open."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def call(argv, **kwargs):
    return subprocess.run(argv, capture_output=True, timeout=25, **kwargs)


def media(stock, file):
    observations = {}
    for name, flags in (("packets", []), ("unfilled_packets", ["-fflags", "+nofillin"])):
        r = call([stock/"ffprobe", "-v", "error", *flags, "-select_streams", "v:0", "-show_packets", "-show_data",
                  "-show_entries", "packet=pts,dts,duration,flags,size,data", "-of", "json", file], check=True)
        observations[name] = json.loads(r.stdout)["packets"]
    r = call([stock/"ffprobe", "-v", "error", "-select_streams", "v:0", "-show_frames", "-show_entries",
              "frame=best_effort_timestamp,pict_type", "-of", "json", file], check=True)
    observations["display"] = json.loads(r.stdout)["frames"]
    r = call([stock/"ffmpeg", "-v", "error", "-threads:v", "1", "-i", file, "-map", "0:v:0", "-pix_fmt", "yuv420p",
              "-threads:v", "1", "-f", "rawvideo", "pipe:1"], check=True)
    observations["pixels"] = r.stdout
    return observations


def resources(log):
    active, counts = {}, Counter()
    for line in log.splitlines():
        fields = line.split()
        if len(fields) != 5 or fields[0] not in ("VIVE_ENCODE", "VIVE_TRANSCODE"):
            continue
        subsystem, action, site, handle, status = fields
        key = (subsystem, site, handle)
        counts[subsystem + "/" + action + "/" + site] += 1
        if action == "acquire":
            assert key not in active and int(handle, 16), line
            active[key] = handle
        if action == "release":
            assert active.pop(key) == handle, line
        assert action != "dirty", line
    assert not active, active
    return counts


def handoff(log, fault):
    roles, events = {}, Counter()
    slot = None
    for line in log.splitlines():
        words = line.split()
        if len(words) != 6 or words[0] != "VIVE_PARALLEL":
            continue
        _, kind, event, what, addr, status = words
        if kind == "worker":
            assert (what, event) not in roles
            roles[what, event] = (addr, status)
        if kind == "queue":
            events[event] += 1
            if event == "put":
                assert slot is None
                slot = what, addr, status
            if event in ("get", "drop"):
                assert slot == (what, addr, status), (slot, words)
                slot = None
    assert slot is None
    for role in ("encode", "decode"):
        assert roles[role,"start"][0] == roles[role,"finish"][0]
    assert roles["encode","start"][0] != roles["decode","start"][0]
    assert roles["decode","join"] == roles["decode","finish"]
    if not fault:
        assert all(status == "1" for _,status in roles.values())
        assert events["put"] == events["get"] == 29
    elif fault == "full":
        assert events["full"] and events["put"] == events["drop"] == events["refused"] == events["cancel"] == 1
        assert events["get"] == 0
    return {"worker_events": {"/".join(key): val for key,val in roles.items()}, "queue": dict(events)}


def recode(app, src, out, env):
    argv = [app, "-v", "error", "-y", "-threads:v", "1", "-f", "matroska", "-i", src,
            "-map", "0:v:0", "-an", "-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3",
            "-threads:v", "1", "-f", "matroska", out]
    result = call(argv, env=env)
    captured = {k: v for k, v in env.items() if k.startswith(("VIVE_", "LD_PRELOAD", "ASAN_OPTIONS", "UBSAN_OPTIONS"))}
    (out.parent / "process.json").write_text(json.dumps({"argv": list(map(str, argv)), "environment": captured,
                                                       "exit": result.returncode}, indent=2) + "\n")
    (out.parent / "stdout").write_bytes(result.stdout)
    (out.parent / "stderr").write_bytes(result.stderr)
    return result


def run(stock, app, hook, src_bytes, expected, route, fault, diagnostic, work):
    folder = Path(tempfile.mkdtemp(dir=work))
    src, out, nextfile = (folder/name for name in ("source.mkv", "out.mkv", "replacement"))
    src.write_bytes(src_bytes)
    old_output = b"old output descriptor\n" * 32
    out.write_bytes(old_output)
    target_bytes = None
    if route == "input-link":
        os.link(src, nextfile)
        target_bytes = src_bytes
    elif route == "other-writer":
        target_bytes = b"writer keeps its own named file\n"
        nextfile.write_bytes(target_bytes)
    env = {k:v for k,v in os.environ.items() if not k.startswith(("VIVE_", "LD_PRELOAD"))}
    env.update({"LD_PRELOAD": str(hook), "VIVE_WITNESS_OUTPUT": str(out)})
    if route != "stable":
        env["VIVE_WITNESS_REPLACEMENT"] = str(nextfile)
    if diagnostic:
        env.update(VIVE_ENCODE_TRACE="1", VIVE_TRANSCODE_TRACE="1", VIVE_RECODE_TRACE="1", VIVE_PARALLEL_TRACE="1")
    if fault == "write":
        env["VIVE_ENCODE_FAIL"] = "write:3"
    elif fault == "full":
        env["VIVE_PARALLEL_CANCEL_FULL"] = "1"
    with out.open("rb") as observer:
        before = os.fstat(observer.fileno())
        r = recode(app, src, out, env)
        stderr = r.stderr.decode(errors="replace")
        logs = re.findall(r"^OUTPUT_OPEN fd=(\d+) held=(\d+) named=(\d+) bytes=(\d+)$", stderr, re.M)
        assert len(logs) == 1, stderr
        _, held, named, prior = map(int, logs[0])
        state = os.fstat(observer.fileno())
        assert before.st_ino == state.st_ino == held and out.stat().st_ino == named and prior == len(old_output)
        assert (held == named) == (route == "stable")
        assert state.st_nlink == (1 if route == "stable" else 0)
        data = observer.read()
    assert src.read_bytes() == src_bytes and (r.returncode != 0) == bool(fault), stderr
    if target_bytes is not None:
        assert out.read_bytes() == target_bytes
    if route == "input-link":
        assert src.stat().st_ino == out.stat().st_ino
    held_file = folder / "held-output.mkv"
    held_file.write_bytes(data)
    assert data.startswith(b"\x1aE\xdf\xa3"), "no physical Matroska header appeared on the held descriptor"
    counts = resources(stderr) if diagnostic else {}
    if diagnostic:
        assert sum(n for k, n in counts.items() if "/release/" in k) == 9, counts
    parallel = handoff(stderr, fault) if diagnostic else {}
    if fault == "write":
        assert counts["VIVE_ENCODE/write/ok"] == 2 and counts["VIVE_ENCODE/write/error"] == 1, counts
        assert counts["VIVE_ENCODE/release/encoder"] and counts["VIVE_TRANSCODE/release/decoder"], counts
    if not fault:
        assert media(stock, held_file) == expected
    return {"app": str(app), "route": route, "fault": fault, "exit": r.returncode,
            "held_output_bytes": len(data), "held_output_links": state.st_nlink,
            "physical_input_preserved": True, "replacement_preserved": target_bytes is not None,
            "stock_packets": None if fault else len(expected["packets"]),
            "stock_display_pictures": None if fault else len(expected["display"]),
            "stock_pixel_bytes": None if fault else len(expected["pixels"]),
            "capture_dir": str(folder), "counts": dict(counts), **parallel}


def refused_before_open(stock, app, hook, rotated, work):
    folder = Path(tempfile.mkdtemp(dir=work))
    src, dst, staged = (folder / name for name in ("rotated.mkv", "existing.mkv", "input-link"))
    original = rotated.read_bytes()
    src.write_bytes(original)
    dst.write_bytes(b"existing output untouched")
    os.link(src, staged)
    probe = call([stock / "ffprobe", "-v", "error", "-select_streams", "v:0", "-show_entries",
                  "stream_side_data=side_data_type,rotation", "-of", "json", src], check=True)
    side_data = json.loads(probe.stdout)["streams"][0]["side_data_list"]
    assert any(s.get("side_data_type") == "Display Matrix" and s.get("rotation") == 90 for s in side_data)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("VIVE_", "LD_PRELOAD"))}
    env.update(LD_PRELOAD=str(hook), VIVE_WITNESS_OUTPUT=str(dst), VIVE_WITNESS_REPLACEMENT=str(staged))
    dst_before = dst.stat()
    result = recode(app, src, dst, env)
    log = result.stderr.decode(errors="replace")
    assert result.returncode == 1 and "stream display matrix or cropping" in log and "OUTPUT_OPEN" not in log, log
    assert staged.samefile(src) and src.read_bytes() == original
    assert dst.stat().st_ino == dst_before.st_ino and dst.read_bytes() == b"existing output untouched"
    return {"app": str(app), "exit": result.returncode, "side_data": side_data, "output_open": False,
            "capture_dir": str(folder)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "public", "diagnostic", "preload", "source", "reference", "work", "report"):
        p.add_argument("--" + name, required=True, type=Path)
    p.add_argument("--rotated", type=Path)
    a = p.parse_args()
    a.work.mkdir(parents=True, exist_ok=True)
    expected = media(a.stock, a.reference)
    assert len(expected["display"]) == len(expected["packets"]) == len(expected["unfilled_packets"]) == 29
    assert any(pic["pict_type"] == "B" for pic in expected["display"])
    rows = [run(a.stock, app.resolve(), a.preload.resolve(), a.source.read_bytes(), expected, route, fail, diag, a.work)
            for app, diag, fail in [(a.public, False, None), (a.diagnostic, True, None), (a.diagnostic, True, "write"),
                                    (a.diagnostic, True, "full")]
            for route in ("stable", "input-link", "other-writer")]
    a.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} physical open/rename schedules; public and diagnostic success compared to {len(expected['packets'])} stock packets")
    if a.rotated:
        metadata = [refused_before_open(a.stock, app.resolve(), a.preload.resolve(), a.rotated, a.work)
                    for app in (a.public, a.diagnostic)]
        a.report.with_suffix(".metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
        print("Both profiles refused the rotated control before any writable output open")
