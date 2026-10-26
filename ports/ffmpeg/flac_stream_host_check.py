"""Replay host allocation failures and exact FLAC input handoff."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import verify_reference
from flac_check import footer, raw_frame
from flac_encode_precision_check import signal
from flac_framing_check import header
from flac_output_check import checked, read_before_eof
from flac_precision_check import commented, sample_bytes
from flac_stream_check import Clip, ROOT, command, clips, stream
from reference import REVISION


def build(native, cc, out, sanitized):
    out.mkdir()
    flags = [cc, "-std=c11", "-O2", "-I", HERE, "-I", ROOT/"core/runtime"]
    if sanitized:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    sources = []
    for name in ("flac_stream_start", "flac_stream_block", "flac_stream_layout", "flac_stream_packet", "flac_frame"):
        module = "flac.vive" if name == "flac_frame" else "flac_stream.vive"
        source = out / (name + ".c")
        with source.open("wb") as f:
            subprocess.run([native, "export", HERE/module, name, "vive_"+name], stdout=f, check=True)
        sources.append(source)
    host = out / "host.o"
    subprocess.run([*flags, "-Dmalloc=probe_malloc", "-Drealloc=probe_realloc", "-Dfree=probe_free",
                    "-c", HERE/"flac_stream.c", "-o", host], check=True)
    exe = out / "probe"
    subprocess.run([*flags, HERE/"flac_stream_probe.c", host, *sources, "-o", exe], check=True)
    return exe


def fixture():
    # A compact first frame publishes PCM before the second frame grows the
    # compressed buffer. A layout comment exercises the metadata allocation.
    n, ch, bits = 4096, 3, 24
    constants = [[v] for v in (-17, 23, 41)]
    planes = signal(bits, ch, "noise", n)
    first, _ = raw_frame(ch-1, n, constants, bits, 6)
    second, _ = raw_frame(ch-1, n, planes, bits, 6)
    # raw_frame supplies number zero; the second header has a two-byte block length.
    second = footer(header(second[2], second[3], b"\x01", second[5:7]) + second[8:-2])
    packets = [first, second]
    encoded = commented(stream(packets, n, ch, bits, 2*n), [b"WAVEFORMATEXTENSIBLE_CHANNEL_MASK=0x103"])
    first_pcm = sample_bytes(constants, bits, 4) * n
    return Clip("reader", encoded, packets, first_pcm + sample_bytes(planes, bits, 4), ch, bits, n), first_pcm


def exercise(exe, clip, first_pcm):
    def pull(data, expected, ok, deny=0):
        with tempfile.TemporaryFile() as f:
            f.write(data)
            f.seek(0)
            r = subprocess.run([exe, "strict", str(deny)], stdin=f, capture_output=True)
        assert r.returncode == (0 if ok else 1), r.stderr
        attempts, acquired, released, frames = map(int, r.stderr.split())
        assert acquired == released and r.stdout in expected, (deny, frames, r.stderr)
        return attempts, frames

    attempts, _ = pull(clip.stream, (clip.pcm,), True)
    published = []
    for deny in range(1, attempts+1):
        actual, frames = pull(clip.stream, (b"", first_pcm), False, deny)
        assert actual == deny
        published.append(frames)
    assert 0 in published and 1 in published
    first = clip.head + clip.packets[0]
    damaged = clip.stream[:-1] + bytes([clip.stream[-1] ^ 1])
    for data, pcm in [(first[:8], b""), (clip.head[:-1], b""), (first[:-1], b""),
                      (first, first_pcm), (clip.stream[:-1], first_pcm), (damaged, first_pcm),
                      (clip.stream+b"sentinel", clip.pcm)]:
        pull(data, (pcm,), False)
    # Exercise the shared partial-unary path in a second fixture.
    rice = next(c for c in clips() if c.name == "rice4-unary")
    pull(rice.stream, (rice.pcm,), True)

    with subprocess.Popen([exe, "handoff", "0"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as proc, ThreadPoolExecutor(1) as io:
        try:
            assert proc.stdin.write(first) == len(first)
            assert read_before_eof(proc.stdout.fileno(), len(first_pcm)) == first_pcm and proc.poll() is None
            suffix = clip.packets[1] + b"sentinel"
            sent = io.submit(proc.stdin.write, suffix)
            tail = read_before_eof(proc.stdout.fileno(), len(clip.pcm)-len(first_pcm))
            assert tail == clip.pcm[len(first_pcm):] and sent.result() == len(suffix)
            assert proc.wait(timeout=8) == 0, proc.stderr.read()
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
    return {"denied_allocations": attempts, "frames_published_before_each_denial": published,
            "allocation_identity_and_exact_release": True, "refusal_outputs_untouched": True,
            "truncated_metadata_or_frame": 5, "corrupt_footer": 1, "trailing_input": 1,
            "generic_unary_fixture": rice.name, "pcm_bytes_before_second_frame": len(first_pcm),
            "pcm_bytes_total": len(clip.pcm), "raw_descriptor_suffix_bytes": 8}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c", type=Path, default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--reference", type=Path, help="Also decode the fixture with pinned FFmpeg.")
    p.add_argument("--cli", type=Path, help="Also decode the fixture with the standalone audio command.")
    p.add_argument("--sanitize", action="store_true", help="Repeat the release probe with ASan and UBSan.")
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    clip, first_pcm = fixture()
    replay = 'python3 ports/ffmpeg/flac_stream_host_check.py --native-c "$NATIVEC"'
    report = {"host": platform.system()+" "+platform.machine(),
              "probe": "ports/ffmpeg/flac_stream_probe.c",
              "allocator_scope": "Only the flac_stream.c translation unit interposes malloc, realloc and free.",
              "checked_sources": ["ports/ffmpeg/flac_stream.vive", "ports/ffmpeg/flac.vive"]}
    if a.reference:
        replay += ' --reference "$FFMPEG"'
        version = verify_reference(a.reference)[0]
        assert checked([a.reference, "-v", "error", "-xerror", "-f", "flac", "-i", "pipe:0",
                        "-f", "s32le", "pipe:1"], input=clip.stream) == clip.pcm
        report["reference"] = {"version": version, "revision": REVISION, "pcm_equal": True}
    if a.cli:
        replay += ' --cli "$APP"'
        assert checked(command(a.cli, "-", "s32le", "s32le"), input=clip.stream) == clip.pcm
        report["standalone_cli_pcm_equal"] = True
    with tempfile.TemporaryDirectory(prefix="vive-flac-reader-") as tmp:
        for profile in (["release", "asan_ubsan"] if a.sanitize else ["release"]):
            exe = build(a.native_c.resolve(), a.cc, Path(tmp)/profile, profile != "release")
            report[profile] = exercise(exe, clip, first_pcm)
    if a.sanitize:
        assert report["release"] == report["asan_ubsan"]
        replay += " --sanitize"
    report["replay"] = replay + ' --report "$REPORT"'
    if a.report:
        a.report.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report["release"]))


if __name__ == "__main__":
    main()
