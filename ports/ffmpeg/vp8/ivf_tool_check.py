"""Compare the standalone VP8 IVF reader and VP8 raster with pinned FFmpeg."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from ivf_check import run, timeline
from registered_check import input_pixels


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--candidate", required=True, type=Path)
    cli.add_argument("--stock", required=True, type=Path)
    cli.add_argument("--encoder", default="ffmpeg")
    cli.add_argument("--libwebp-oracle", required=True, type=Path)
    cli.add_argument("--regression-control", type=Path, help="baseline 5fc6565 raw keyframe decoder")
    cli.add_argument("--work", required=True, type=Path)
    cli.add_argument("--results", required=True, type=Path)
    a = cli.parse_args()
    candidate, stock, work = a.candidate.resolve(), a.stock.resolve(), a.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    cases, regression = [], []

    def decode(clip):
        p = run([stock, "-v", "error", "-xerror", "-threads", "1", "-f", "ivf", "-i", "pipe:0",
                 "-fps_mode", "passthrough", "-f", "rawvideo", "-pix_fmt", "yuv420p", "pipe:1"], clip)
        assert p.returncode == 0, p.stderr
        return p.stdout

    def check(name, clip):
        path = work / (name + ".ivf")
        path.write_bytes(clip)
        info = run([candidate, "info", "ivf", "-", "-"], clip)
        assert info.returncode == 0, info.stderr
        meta = json.loads(info.stdout)
        rows = timeline(clip)
        assert meta["packets"] == len(rows)
        assert meta["keyframes"] == sum(not (pkt[0] & 1) for _, _, pkt in rows)
        assert meta["shown"] == sum(bool(pkt[0] & 16) for _, _, pkt in rows)
        assert (meta["first_pts"], meta["last_pts"]) == (rows[0][1], rows[-1][1])
        expected = decode(clip)
        pipe = run([candidate, "decode", "ivf", "-", "-"], clip)
        target = work / "frame.yuv"
        named = run([candidate, "decode", "ivf", path, target])
        assert pipe.returncode == named.returncode == 0 and pipe.stdout == expected == target.read_bytes(), name
        assert meta["visible_bytes"] == len(expected)
        cases.append({"case": name, "properties": meta})

    w, h, frames = 37, 29, 8
    for profile in range(4):
        path = work / "encoder.ivf"
        p = run([a.encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", f"{w}x{h}",
                 "-r", "12", "-i", "pipe:0", "-c:v", "libvpx", "-threads", "1", "-g", "1",
                 "-profile:v", str(profile), "-b:v", "0", "-crf", "20", "-f", "ivf", "-y", path],
                 input_pixels(w, h, frames))
        assert p.returncode == 0, p.stderr
        encoded = path.read_bytes()
        rows = timeline(encoded)
        assert len(rows) == frames and all(((pkt[0] >> 1) & 7) == profile for _, _, pkt in rows)
        raw = []
        for _, _, packet in rows:
            chunk = b"VP8 " + struct.pack("<I", len(packet)) + packet + bytes(len(packet) & 1)
            webp = b"RIFF" + struct.pack("<I", 4 + len(chunk)) + b"WEBP" + chunk
            second = run([a.libwebp_oracle, "yuv"], webp)
            assert second.returncode == 0, second.stderr
            raw.append(second.stdout)
        assert b"".join(raw) == decode(encoded)
        if a.regression_control:
            base = run([a.regression_control, "decode", "raw", "-", "-"], rows[0][2])
            assert base.returncode == 0 and len(base.stdout) == len(raw[0])
            differences = [i for i,(x,y) in enumerate(zip(base.stdout, raw[0])) if x != y]
            assert bool(differences) == (profile in (1, 3))
            regression.append({"profile":profile,"first_keyframe_different_bytes":len(differences),
                               "first_byte":differences[0] if differences else None})
        check(f"profile-{profile}", encoded)
        if profile == 1:
            sample = bytearray(encoded)
    rows = timeline(sample)
    hidden = bytearray(sample)
    hidden[rows[2][0] + 12] &= ~16
    check("hidden-keyframe", hidden)
    unknown = bytearray(sample)
    unknown[24:28] = bytes([255]) * 4
    check("unknown-declared-count", unknown)
    timestamp = bytearray(sample)
    for i, (pos, _, _) in enumerate(rows):
        struct.pack_into("<Q", timestamp, pos + 4, (1 << 40) + 7 * i)
    check("wide-timestamps", timestamp)

    chroma = ((w + 1) // 2) * ((h + 1) // 2)
    static = input_pixels(w, h, 1)
    patterns = {
        "solid": (bytes([82]) * (w*h) + bytes([90]) * chroma + bytes([240]) * chroma) * frames,
        "static-texture": static * frames,
        "color-change": b"".join(bytes([82+i]) * (w*h) + bytes([90+i]) * chroma +
                                 bytes([240-i]) * chroma for i in range(frames)),
        "moving": input_pixels(w, h, frames),
    }
    for profile in range(4):
        for name, samples in patterns.items():
            path = work / "mixed-profile.ivf"
            p = run([a.encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p",
                     "-s", f"{w}x{h}", "-r", "12", "-i", "pipe:0", "-c:v", "libvpx",
                     "-threads", "1", "-g", "100", "-auto-alt-ref", "0", "-lag-in-frames", "0",
                     "-profile:v", str(profile), "-slices", str(1 << profile), "-b:v", "180k",
                     "-f", "ivf", "-y", path], samples)
            assert p.returncode == 0, p.stderr
            clip = path.read_bytes()
            assert sum(bool(pkt[0] & 1) for _, _, pkt in timeline(clip)) == frames-1
            check(f"{name}-profile-{profile}", clip)

    interframe = bytearray(sample)
    interframe[rows[-1][0] + 12] |= 1
    mixed = work / "interframes.ivf"
    p = run([a.encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", f"{w}x{h}",
             "-r", "12", "-i", "pipe:0", "-c:v", "libvpx", "-threads", "1", "-g", "4",
             "-b:v", "180k", "-f", "ivf", "-y", mixed], input_pixels(w, h, frames))
    assert p.returncode == 0, p.stderr
    check("mixed-key-inter", mixed.read_bytes())
    mixed_info = json.loads(run([candidate, "info", "ivf", mixed, "-"]).stdout)
    actual_keys = sum(not (pkt[0] & 1) for _, _, pkt in timeline(mixed.read_bytes()))
    assert mixed_info["packets"] == mixed_info["shown"] == frames and 0 < actual_keys < frames
    assert mixed_info["keyframes"] == actual_keys
    mixed_rows = timeline(mixed.read_bytes())
    missing_key = mixed.read_bytes()[:32] + mixed.read_bytes()[mixed_rows[1][0]:]
    hidden_inter = bytearray(mixed.read_bytes())
    hidden_inter[mixed_rows[1][0] + 12] &= ~16
    check("hidden-interframe", hidden_inter)
    damaged = bytearray(sample)
    damaged[rows[-1][0] + 12 + 3] ^= 0xff
    target = work / "keep"
    failures = []
    for label, data in (("truncated container", sample[:-1]), ("corrupted late frame type", interframe),
                        ("interframe without a keyframe", missing_key),
                        ("late damaged sync code", damaged)):
        target.write_bytes(b"keep existing")
        absent = work / (label + ".absent")
        for dest in ("-", target, absent):
            p = run([candidate, "decode", "ivf", "-", dest], data)
            assert p.returncode == 1 and not p.stdout and b"invalid or unsupported" in p.stderr, label
        assert target.read_bytes() == b"keep existing" and not absent.exists()
        failures.append(label)
    a.results.write_text(json.dumps({"streams": cases, "real_interframe_info": mixed_info,
                                     "transactional_refusals": failures, "baseline_filter_control":regression}, indent=2) + "\n")
    print(f"{len(cases)} whole streams, {sum(c['properties']['shown'] for c in cases)} visible frames and {len(failures)} transactional refusals")


if __name__ == "__main__":
    main()
