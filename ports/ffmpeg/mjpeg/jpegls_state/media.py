"""Compare original JPEG-LS decoders and encoders on FATE and CharLS pictures."""
import argparse
from pathlib import Path
import json
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mjpeg.mjpeg_tables.products import worker_logs


def run(binary, args, data=None):
    p = subprocess.run([binary, "-nostdin", "-v", "error", "-threads", "1", *args],
                       input=data, capture_output=True, timeout=90)
    return p.returncode, p.stdout, re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ PTR", p.stderr)


def decode(binary, path, fmt=None):
    fmt = ["-pix_fmt", fmt] if fmt else []
    return run(binary, ["-i", path, "-map", "0:v:0", "-frames:v", "1", "-threads", "1",
                        "-c:v", "rawvideo", *fmt, "-f", "rawvideo", "pipe:1"])


def reference(exe, path):
    result = subprocess.run([exe, path], capture_output=True, timeout=90)
    if result.returncode:
        return None, result.stderr.decode().strip(), b""
    width, height, bits, channels, mode, near = map(int, result.stderr.split())
    fmt = ("gray" if bits <= 8 else "gray16le") if channels == 1 else ("rgb24" if bits <= 8 else "rgb48le")
    return dict(width=width, height=height, bits=bits, channels=channels, mode=mode,
                near=near, fmt=fmt), "", result.stdout


def inputs(fate, charls):
    yield from sorted(fate.glob("*.jls"))
    yield from sorted((charls/"test/conformance").glob("*.jls"))
    yield from sorted((charls/"test/jlsimage").glob("*.jls"))
    for filename in ("tulips-gray-8bit-512-512-hp-encoder.jls", "mr2_unc.jls", "test.jls"):
        yield charls/"test"/filename
    yield from sorted((charls/"unittest").glob("test*rm*.jls"))
    yield charls/"unittest/8bit-monochrome-2x2.jls"


def decoder_rows(products, fate, charls, exe, sample_interleave=False):
    rows = []
    for path in inputs(fate, charls):
        info, refusal, picture = reference(exe, path)
        stock, selected = [decode(p, path, info["fmt"] if info else None) for p in products]
        sample = info and info["mode"] == 2 and info["channels"] == 3 and info["bits"] <= 8
        if sample_interleave and sample:
            assert selected[:2] == (0,picture), path
        elif not info and stock[0] and not stock[1]:
            # Original FFmpeg can interleave decoder, filter and encoder teardown.
            assert stock[:2] == selected[:2], path
            assert worker_logs(stock[2]) == worker_logs(selected[2]), path
        else:
            assert stock == selected, path
        raw = selected[1]
        different = sum(a != b for a, b in zip(raw, picture)) + abs(len(raw)-len(picture))
        rows.append(dict(file=path.name, encoded_bytes=path.stat().st_size, charls=info,
                         charls_refusal=refusal, status=selected[0], output_bytes=len(raw),
                         native_diagnostics=stock[2].decode(errors="replace"),
                         stock_output_differs=stock[:2] != selected[:2],
                         different_reference_bytes=different if info else None))
        if stock[2] != selected[2]:
            rows[-1]["selected_diagnostics"] = selected[2].decode(errors="replace")
    return rows


def encoder_rows(products, original, exe, work):
    # These original photographs exercise every encoder layout, including the
    # BGR entry, and the 12-bit conformance image exercises the gray16 entry.
    pictures = [("test8.ppm", "rgb24"), ("test8.ppm", "bgr24"), ("test8r.pgm", "gray"),
                ("test16.pgm", "gray16le")]
    rows = []
    for filename, fmt in pictures:
        path = original/"test/conformance"/filename
        _, dimensions, maximum, original_data = path.read_bytes().split(b"\n", 3)
        width, height = map(int, dimensions.split())
        data = original_data
        if fmt == "bgr24":
            red, blue = data[0::3], data[2::3]
            remapped = bytearray(data)
            remapped[0::3], remapped[2::3] = blue, red
            data = bytes(remapped)
        elif fmt == "gray16le":
            maxval = int(maximum)
            shift = 16-maxval.bit_length()
            samples = [int.from_bytes(data[i:i+2], "big") << shift for i in range(0,len(data),2)]
            data = b"".join(sample.to_bytes(2,"little") for sample in samples)
        for near in (0, 1, 2):
            args = ["-f", "rawvideo", "-pixel_format", fmt, "-video_size", f"{width}x{height}",
                    "-i", "pipe:0", "-map", "0:v:0", "-frames:v", "1", "-c:v", "jpegls",
                    "-pred", str(near), "-threads", "1", "-f", "image2pipe", "pipe:1"]
            stock, selected = [run(p, args, data) for p in products]
            assert stock == selected and stock[0] == 0 and stock[1], (filename, fmt, near, stock[2])
            film = work/f"{path.stem}-{fmt}-{near}.jls"
            film.write_bytes(selected[1])
            info, error, ref = reference(exe, film)
            assert info and info["near"] == near, (film, error)
            native, checked = [decode(p, film, info["fmt"]) for p in products]
            assert native == checked and native[:2] == (0, ref), film
            input_bytes = original_data if fmt == "bgr24" else data
            if fmt == "gray16le":
                delta = max(abs(int.from_bytes(input_bytes[i:i+2],"little")-int.from_bytes(ref[i:i+2],"little"))
                            for i in range(0,len(ref),2))
            else:
                delta = max(abs(x-y) for x,y in zip(input_bytes, ref))
            assert len(input_bytes) == len(ref) and delta <= near, (film,delta,near)
            rows.append(dict(file=filename, layout=fmt, near=near, encoded_bytes=len(selected[1]),
                             independently_decoded_bytes=len(ref), max_sample_error=delta))
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "fate", "charls", "reference", "work"):
        p.add_argument("--"+arg, required=True, type=Path)
    p.add_argument("--decode-only", action="store_true")
    a = p.parse_args()
    a.work.mkdir(parents=True, exist_ok=True)
    products = [b/"ffmpeg" for b in (a.stock, a.vive)]
    rows = decoder_rows(products, a.fate, a.charls, a.reference)
    result = dict(decoder=rows)
    (a.work/"results.json").write_text(json.dumps(result, indent=2)+"\n")
    if not a.decode_only:
        result["encoder"] = encoder_rows(products, a.charls, a.reference, a.work)
        (a.work/"results.json").write_text(json.dumps(result, indent=2)+"\n")
    print(len(rows), "original JPEG-LS decoder inputs,", len(result.get("encoder", [])), "encoder cases")
