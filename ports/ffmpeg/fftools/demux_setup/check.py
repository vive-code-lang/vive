"""Compare real input setup, attachment extraction and tiled HEIF decoding."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import wave


def fixtures(stock, folder, broad):
    video = bytearray(b"YUV4MPEG2 W16 H8 F4:1 Ip A1:1 C420jpeg\n")
    for i in range(8):
        video.extend(b"FRAME\n")
        video.extend(bytes((x * 17 + (x // 16) * 3 + i) % 256 for x in range(192)))
    (folder / "in.y4m").write_bytes(video)
    if not broad: return
    with wave.open(str(folder / "in.wav"), "wb") as out:
        out.setparams((2, 2, 8000, 0, "NONE", "uncompressed"))
        out.writeframes(bytes(range(256)) * 128)
    (folder / "in.srt").write_text("1\n00:00:00,250 --> 00:00:00,750\ntext\n")
    payload = b"binary attachment\0with a newline\n"
    (folder / "seed.bin").write_bytes(payload)
    for dest, name in [("normal.mkv", "embedded.bin"), ("unsafe.mkv", "../escaped.bin"), ("hidden.mkv", ".embedded.bin")]:
        subprocess.run([stock, "-nostdin", "-v", "error", "-y", "-i", "in.y4m", "-c:v", "mpeg4", "-threads", "1",
                        "-attach", "seed.bin", "-metadata:s:t", "mimetype=application/octet-stream",
                        "-metadata:s:t", "filename=" + name, "-bitexact", dest], cwd=folder, check=True)


def cases(broad):
    raw = ["-map", "0:v:0", "-threads", "1", "-c:v", "rawvideo", "-pix_fmt", "yuv420p", "-f", "rawvideo", "-"]
    data = []
    def video(name, options, diagnostic=None):
        data.append((name, [*options, "-i", "in.y4m", *raw], None, diagnostic))
    video("video", [])
    video("explicit-decoder", ["-c:v", "rawvideo"])
    video("unknown-decoder", ["-c:v", "nonexistent"], "Unknown decoder")
    for value in ["all", "codec", "container", "none"]:
        video("crop-" + value, ["-apply_cropping", value])
    video("invalid-crop", ["-apply_cropping", "no_such_mode"], "Invalid apply_cropping")
    video("rotation", ["-display_rotation", "90"])
    video("flip", ["-display_hflip", "-display_vflip"])
    video("rotation-disabled", ["-display_rotation", "-45", "-noautorotate"])
    video("framerate", ["-r", "8"])
    video("bad-framerate", ["-r", "bad-rate"], "Error parsing framerate")
    video("drop-changed", ["-drop_changed", "1"])
    video("reinit-conflict", ["-drop_changed", "1", "-reinit_filter", "1"], "mutually exclusive")
    video("software", ["-hwaccel", "none"])
    video("automatic-device", ["-hwaccel", "auto"])
    video("bad-device", ["-hwaccel", "not-a-device"], "Unrecognized hwaccel")
    video("invalid-output-pixfmt", ["-hwaccel_output_format", "unknown_format"])
    if broad:
        video("input-bsf", ["-bsf:v", "null"])
    video("incompatible-bsf", ["-bsf:v", "vp9_superframe"], "Error initializing bitstream filters")
    video("bad-bsf", ["-bsf:v", "unknown_bsf"], "Error parsing bitstream filter sequence")
    video("video-statistics", [])
    if broad:
        audio = ["-map", "0:a", "-threads", "1", "-c:a", "pcm_s16le", "-f", "s16le", "-"]
        for name, options, error in [
            ("explicit-layout", ["-ch_layout", "stereo"], None),
            ("layout-channel-mismatch", ["-ch_layout", "mono"], "but input has 2 channels"),
            ("bad-channel-layout", ["-ch_layout", "bad-layout"], "Error parsing channel layout"),
            ("no-layout-guess", ["-guess_layout_max", "0"], None),
            ("allow-layout-guess", ["-guess_layout_max", "2"], None),
            ("audio-statistics", [], None),
        ]:
            data.append((name, [*options, "-i", "in.wav", *audio], None, error))
        for name, size, error in [("subtitle-canvas","320x180",None),("bad-canvas","invalid-size","Invalid canvas size")]:
            data.append((name, ["-canvas_size", size, "-i", "in.srt", "-map", "0:s", "-c:s", "srt",
                                "-f", "srt", "-"], None, error))
        end = ["-map", "0:v", "-c", "copy", "-f", "null", "-"]
        data.extend([
            ("extract-tag", ["-dump_attachment:t", "", "-i", "normal.mkv", *end], "embedded.bin", None),
            ("extract-explicit", ["-dump_attachment:t", "chosen.bin", "-i", "unsafe.mkv", *end], "chosen.bin", None),
            ("reject-tag", ["-dump_attachment:t", "", "-i", "unsafe.mkv", *end], None, "is unsafe"),
            ("reject-hidden-tag", ["-dump_attachment:t", "", "-i", "hidden.mkv", *end], None, "is unsafe"),
            ("extract-no-data", ["-dump_attachment:v", "unused.bin", "-i", "in.y4m", *end], None, None),
        ])
    return data


def observe(exe, folder, item):
    name, args, attachment, diagnostic = item
    if attachment: (folder / attachment).unlink(missing_ok=True)
    verbose = name.endswith("-statistics")
    r = subprocess.run([exe, "-nostdin", "-hide_banner", "-nostats", "-v", "verbose" if verbose else "error",
                        "-y", *args], cwd=folder, capture_output=True)
    err = re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", r.stderr)
    if verbose:
        err = b"\n".join(line.split(b"] ", 1)[-1] for line in err.splitlines()
                          if b"Input file #0 (" in line or b"Input stream #0:" in line or b"bytes) demuxed" in line)
        assert b"bytes) demuxed" in err and b"frames decoded;" in err, (name, err)
    extracted = (folder / attachment).read_bytes() if attachment and r.returncode == 0 else b""
    if attachment and not r.returncode: assert extracted == (folder / "seed.bin").read_bytes()
    if diagnostic: assert r.returncode and diagnostic.encode() in err, (name, r.returncode, err)
    else: assert r.returncode == 0, (name, r.returncode, err)
    return r.returncode, r.stdout, err, extracted


def check(stock, checked, broad, samples):
    rows = []
    with tempfile.TemporaryDirectory(prefix="input-descriptors-") as temporary:
        folder = Path(temporary)
        dirs = [folder / "stock", folder / "checked"]
        for target in dirs:
            target.mkdir()
            fixtures(stock, target, broad)
        for item in cases(broad):
            a, b = [observe(exe, target, item) for exe, target in zip((stock, checked), dirs)]
            if a != b: raise ValueError((item[0], a[0], b[0], len(a[1]), len(b[1]), a[2], b[2]))
            rows.append(dict(case=item[0], exit_code=b[0], stdout_bytes=len(b[1]),
                             attachment_bytes=len(b[3]), stats=b[2].decode() if item[0].endswith("-statistics") else None))
        assert not (folder / "escaped.bin").exists()
    if samples:
        for relative, expected in [("heif/gain_map_tmap.heic","0x8ebec3c6"), ("heif-conformance/C007.heic","0x3bf5d001"),
                                   ("heif-conformance/C015.heic","0x01e27e89"), ("heif-conformance/C021.heic","0x01e27e89")]:
            args = ["-nostdin","-v","error","-i",samples / relative,"-frames:v","1","-threads","1","-f","framecrc","-"]
            results = [subprocess.run([exe,*args],capture_output=True,check=True) for exe in (stock,checked)]
            a,b = results
            assert a.stdout == b.stdout and b.stdout.rstrip().endswith(expected.encode()), (relative,a.stdout,b.stdout)
            rows.append(dict(case=relative,exit_code=b.returncode,framecrc=b.stdout.splitlines()[-1].decode()))
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("--full", action="store_true")
    p.add_argument("--samples", type=Path, help="FFmpeg FATE sample root with heif and heif-conformance")
    a = p.parse_args()
    print(json.dumps(check(a.stock.resolve(), a.checked.resolve(), a.full, a.samples), indent=2))
