"""Compare packet records with pinned ffprobe and inspect native handle lifetimes."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import wave

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
sys.path.insert(0, str(PORT / "upstream"))
from packet_probe.build import DEFAULT_BUILD, HERE, NATIVE, build
from media_check import RESIDUAL_CLIP, signal
from reference import REVISION
from y4m_check import planes

FIELDS = ("stream_index", "pts", "dts", "duration", "size", "flags")


def fixtures(ffmpeg, root):
    def encode(*args):
        subprocess.run([ffmpeg, "-nostdin", "-y", "-v", "error", "-xerror", "-threads", "1", *args,
                        "-fflags", "+bitexact", "-flags", "+bitexact", "-threads", "1", out], check=True)

    pcm, raw = root / "input.s16", root / "frames.yuv"
    pcm.write_bytes(signal("correlated", 2, 8000, 16000))
    raw.write_bytes(b"".join(planes(32, 32, i) for i in range(6)))
    audio = ["-f", "s16le", "-ar", "16000", "-ac", "2", "-i", pcm]
    out = root / "mux.mp4"
    encode("-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "32x32", "-framerate", "12", "-i", raw, *audio,
           "-map", "0:v", "-map", "1:a", "-c:v", "mpeg4", "-q:v", "4", "-bf", "2", "-g", "6", "-c:a", "aac",
           "-b:a", "64k", "-movflags", "+faststart")
    out = root / "audio.flac"
    encode(*audio, "-c:a", "flac", "-frame_size", "1024")
    (root / "raw.h264").write_bytes(RESIDUAL_CLIP)
    with wave.open(str(root / "no-packets.wav"), "wb") as f:
        f.setparams((1, 2, 8000, 0, "NONE", "not compressed"))
    (root / "empty").write_bytes(b"")
    (root / "invalid").write_bytes(b"not a media container\x00\xee")


def trace(stderr):
    """A shell can only read when empty, and each native payload leaves it once."""
    live = {"packet": set(), "demux": set()}
    payload = referenced = None
    counts, failures = Counter(), []
    for line in stderr.decode().splitlines():
        if not line.startswith("VIVE_PACKET "):
            continue
        _, action, kind, handle = line.split()
        if action == "refuse":
            failures.append(kind)
            continue
        address = int(handle, 16)
        assert address and kind in live, line
        if action == "acquire":
            assert address not in live[kind], line
            if kind == "packet":
                assert len(live["demux"]) == 1 and not live["packet"], line
            live[kind].add(address)
        else:
            assert address in live[kind], line
            if action == "release":
                if kind == "demux":
                    assert not live["packet"], line
                else:
                    assert payload is None, line
                live[kind].remove(address)
            elif action == "read":
                assert kind == "packet" and payload is None, line
                payload = address
            elif action == "buffer_unref":
                assert payload == address and referenced is None, line
                referenced = address
            elif action == "unref":
                assert payload == referenced == address, line
                payload = referenced = None
            else:
                assert action == "eof" and kind == "packet" and payload is None, line
        counts[action + "_" + kind] += 1
    assert not any(live.values()), live
    for kind in live:
        assert counts["acquire_" + kind] == counts["release_" + kind], counts
    assert counts["read_packet"] == counts["unref_packet"] == counts["buffer_unref_packet"], counts
    return counts, failures


def command(exe, path, options=(), *, stock=False, piped=False, hooks=False, fail=None):
    args = [exe, "-v", "error", "-show_packets", "-of", "json", *options]
    if stock:
        args += ["-show_entries", "packet=" + ",".join(FIELDS) + ":packet_side_data=:packet_tags="]
    target = ("pipe:0" if stock else "-") if piped else str(path)
    env = {k: v for k, v in os.environ.items() if k not in ("VIVE_PACKET_FAIL", "VIVE_PACKET_TRACE")}
    if hooks:
        env["VIVE_PACKET_TRACE"] = "1"
    if fail:
        env["VIVE_PACKET_FAIL"] = fail
    r = subprocess.run([*args, target], input=path.read_bytes() if piped else None, env=env, capture_output=True, timeout=30)
    parsed = json.loads(r.stdout)
    if stock and "packets" in parsed:
        # The ffprobe JSON writer may add side_data_list to AAC packets even with
        # no selected fields inside that section. This profile reports six fields.
        parsed = {"packets": [{k: p[k] for k in FIELDS if k in p} for p in parsed["packets"]]}
    return r.returncode, parsed, r.stderr


def cross(stock, exe, hooked, path, opts, *, pipe=False, valid=True):
    expected = command(stock, path, opts, stock=True, piped=pipe)
    plain = command(exe, path, opts, piped=pipe)
    native = command(hooked, path, opts, piped=pipe, hooks=True)
    assert plain[:2] == native[:2] == expected[:2], (path.name, opts, expected, plain, native)
    assert (plain[0] == 0) == valid, (path, opts, plain)
    counts, failed = trace(native[2])
    assert not failed and counts["acquire_demux"] == int(valid), (path, counts)
    return expected[1].get("packets", []), counts


def compare_files(stock, exe, hooked, root):
    cases, metadata = {}, {}
    for name, file in (("audio_video", "mux.mp4"), ("flac", "audio.flac"), ("h264", "raw.h264"),
                       ("zero_packet_wave", "no-packets.wav"), ("empty_input", "empty"), ("malformed", "invalid")):
        valid = name not in ("empty_input", "malformed")
        packets, counts = cross(stock, exe, hooked, root / file, [], valid=valid)
        if valid:
            assert counts["read_packet"] == len(packets) and counts["eof_packet"] == 1
            assert counts["acquire_packet"] == 1
        else:
            assert not counts
        cases[name] = dict(records=len(packets), custody=dict(counts), success=valid)
        metadata[name] = packets
    mux = metadata["audio_video"]
    streams = {p["stream_index"] for p in mux}
    assert streams == {0, 1} and any(p["pts"] != p["dts"] for p in mux if p["stream_index"] == 0)
    assert any(p["pts"] < 0 for p in mux) and {p["flags"] for p in mux} >= {"K__", "___"}
    assert len(metadata["flac"]) > 1 and len(metadata["h264"]) == 4
    assert all("pts" not in p and "dts" not in p for p in metadata["h264"])
    for name, file in (("pipe_mp4", "mux.mp4"), ("pipe_flac", "audio.flac")):
        packets, counts = cross(stock, exe, hooked, root / file, [], pipe=True)
        assert packets == metadata["audio_video" if name == "pipe_mp4" else "flac"]
        cases[name] = dict(records=len(packets), custody=dict(counts))
    for name, stream, limit in (("video", 0, None), ("audio_first_two", 1, 2), ("first_three", None, 3),
                                ("zero_limit", None, 0), ("absent_stream", 99, None)):
        opts = (["-select_streams", str(stream)] if stream is not None else []) + (
            ["-read_intervals", f"%+#{limit}"] if limit is not None else [])
        packets, counts = cross(stock, exe, hooked, root / "mux.mp4", opts)
        selected = [(n, pkt) for n, pkt in enumerate(mux, 1) if stream is None or pkt["stream_index"] == stream]
        want = selected if limit is None else selected[:limit]
        assert packets == [pkt for _, pkt in want]
        early = limit is not None and len(want) == limit
        reads = (want[-1][0] if want else 0) if early else len(mux)
        assert counts["read_packet"] == reads and counts["eof_packet"] == int(not early)
        assert counts["acquire_packet"] == int(limit != 0), (opts, counts)
        cases[name] = dict(records=len(packets), custody=dict(counts))
    return cases, metadata


def refusals(exe, file, packets):
    results = {}
    n = len(packets)
    for site, occurrence, expected_rows in (("open", 1, 0), ("info", 1, 0), ("alloc", 1, 0), ("read", 2, 1),
            ("fields", 2, 1), ("unref", 2, 1), ("write", 2, 1), ("free", 1, n), ("close", 1, n)):
        schedule = f"{site}:{occurrence}"
        code, obj, stderr = command(exe, file, hooks=True, fail=schedule)
        counts, failed = trace(stderr)
        assert code == 1 and failed == [site] and obj.get("packets", []) == packets[:expected_rows], (schedule, obj, stderr)
        assert counts["acquire_demux"] == int(site != "open")
        assert counts["release_packet"] == int(site not in ("open", "info", "alloc")), counts
        results[schedule] = dict(records=expected_rows, custody=dict(counts))
    code, obj, stderr = command(exe, file, ["-read_intervals", "%+#3"], hooks=True, fail="free:1")
    counts, failed = trace(stderr)
    assert code == 1 and failed == ["free"] and obj == {"packets": packets[:3]} and counts["release_packet"] == 1
    results["early_stop_free"] = dict(records=3, custody=dict(counts))
    rd, wr = os.pipe()
    os.close(rd)
    try:
        proc = subprocess.run([exe, "-show_packets", "-of", "json", file], stdout=wr, stderr=subprocess.PIPE,
                              env={**os.environ, "VIVE_PACKET_TRACE": "1"}, timeout=30)
    finally:
        os.close(wr)
    counts, failed = trace(proc.stderr)
    assert proc.returncode == 1 and not failed and counts["read_packet"] == counts["release_packet"] == 1, counts
    results["closed_stdout"] = dict(custody=dict(counts))
    return results


def rejected_sources(native, root):
    cases = (
        ("drop_session", """proc bad in demux:Demux ok - err -
  drop demux
  return ok
end""", "'Demux' has no implicit disposer"),
        ("drop_packet", """proc bad in p:Packet ok - err -
  drop p
  return ok
end""", "'Packet' has no implicit disposer"),
        ("double_readout", """proc bad in p:Packet ok - err -
  locals e:EmptyPacket row:PacketRow
  call packet_row p e row else release
  drop row
  call empty_free e else refused
  call packet_row p e row else release
  drop row
  call empty_free e else refused
  return ok
release: call empty_free e -> refused refused
refused: return err
end""", "'p' is not definitely live"),
        ("read_empty", """proc bad in p:EmptyPacket ok - err -
  locals e:EmptyPacket row:PacketRow
  call packet_row p e row else refused
  drop row
  return ok
refused: return err
end""", "expected Packet, found EmptyPacket"),
        ("forget_shell", """proc bad in p:Packet ok - err -
  locals e:EmptyPacket row:PacketRow
  call packet_row p e row else release
  drop row
  return ok
release: call empty_free e -> refused refused
refused: return err
end""", "'e' must be vacant"),
        ("double_close", """proc bad in d:Demux ok - err -
  call demux_close d else refused
  call demux_close d else refused
  return ok
refused: return err
end""", "'d' is not definitely live"),
        ("forge_packet", """proc bad in handle:word p?:Packet ok p err handle
  pack p handle
  return ok
end""", "private to its module"),
    )
    shutil.copyfile(HERE / "demux.vive", root / "demux.vive")
    for name, body, message in cases:
        source = root / f"{name}.vive"
        source.write_text("import demux.vive\n" + body + "\n")
        res = subprocess.run([native, "export", source, "bad", "bad", "--trust-foreign-module", root / "demux.vive"],
                             capture_output=True, text=True)
        assert res.returncode and message in res.stderr, (name, message, res.stdout, res.stderr)
    denied = subprocess.run([native, "export", HERE / "probe.vive", "show_packets", "vive_show_packets"], capture_output=True)
    assert denied.returncode and not denied.stdout and b"requires host trust for declaring module" in denied.stderr
    return [name for name, _, _ in cases] + ["untrusted_export"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg-build", type=Path, default=DEFAULT_BUILD)
    parser.add_argument("--stock-build", type=Path, default=DEFAULT_BUILD.parent / "stock")
    parser.add_argument("--native-c", type=Path, default=NATIVE)
    parser.add_argument("--library-build-receipt", type=Path, help="media_build.py receipt for the linked FFmpeg libraries")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-packet-probe-check-") as directory:
        tmp = Path(directory)
        exe = build(tmp / "vive-ffprobe", args.ffmpeg_build, args.native_c, sanitize=args.sanitize)
        hooked = build(tmp / "vive-ffprobe-traced", args.ffmpeg_build, args.native_c, True, args.sanitize)
        stock = args.stock_build.resolve()
        fixtures(stock / "ffmpeg", tmp)
        cases, packets = compare_files(stock / "ffprobe", exe, hooked, tmp)
        failures = refusals(hooked, tmp / "mux.mp4", packets["audio_video"])
        rejected = rejected_sources(args.native_c.resolve(), tmp)
    report = dict(ffmpeg_revision=REVISION, ffmpeg_version=subprocess.check_output(
                  [stock / "ffprobe", "-version"], text=True).splitlines()[0], linked_profile=args.ffmpeg_build.name,
                  sanitized_host_and_vive=args.sanitize, cases=cases, packets=packets, failures=failures, rejected=rejected)
    if args.library_build_receipt:
        receipt = json.loads(args.library_build_receipt.read_text())
        report["library_build"] = {k: receipt[k] for k in ("ffmpeg_revision", "vive_revision", "profile", "system", "architecture", "cc")}
        assert report["library_build"]["ffmpeg_revision"] == REVISION
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(cases)} stock comparisons, {len(failures)} error paths and {len(rejected)} source rejections passed.")
