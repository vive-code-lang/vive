"""Compare raw FLAC headers, metadata, padding, packets and trailer updates through the public tools."""
import argparse
import json
from pathlib import Path
import struct
import subprocess


def metadata(data):
    pos = 4
    if data[:pos] != b"fLaC":
        return [], data
    blocks = []
    while True:
        header = data[pos:pos+4]
        length = int.from_bytes(header[1:], "big")
        pos += 4
        payload = data[pos:pos+length]
        if len(header) != 4 or len(payload) != length:
            raise ValueError("incomplete FLAC metadata")
        blocks.append((header[0] & 127, payload))
        pos += length
        if header[0] & 128:
            return blocks, data[pos:]


def encode(bin_dir, sink, layout, samples, opts, stream):
    dest = "pipe:1" if stream else sink
    cmd = [bin_dir / "ffmpeg", "-nostdin", "-v", "error", "-y", "-f", "s16le", "-ar", "44100",
           "-channel_layout", layout, "-i", "pipe:0", "-c:a", "flac", "-flags:a", "+bitexact",
           "-fflags", "+bitexact", *opts, "-f", "flac", dest]
    p = subprocess.run(cmd, input=samples, capture_output=True, check=True)
    return p.stdout if stream else sink.read_bytes()


def exercise(stock, checked, out):
    out.mkdir(parents=True, exist_ok=True)
    cases = (
        ("mono-default", "mono", 1, [], 8192),
        ("stereo-tags", "stereo", 2, ["-metadata", "title=example=é", "-metadata",
         "album_artist=Vive/FFmpeg", "-metadata_header_padding", "0"], 0),
        ("channel-mask", "2.1", 3, ["-metadata_header_padding", "7"], 7),
        ("supplied-channel-mask", "2.1", 3, ["-metadata", "WAVEFORMATEXTENSIBLE_CHANNEL_MASK=0xb",
         "-metadata_header_padding", "1"], 1),
        ("headerless", "stereo", 2, ["-write_header", "0"], None),
        ("max-padding", "mono", 1, ["-metadata_header_padding", "16777216"], 0xffffff),
    )
    rows = []
    for name, layout, channels, options, padding in cases:
        samples = b"".join(struct.pack("<h", (i*7411 + ch*3613) % 65536 - 32768)
                           for i in range(4609) for ch in range(channels))
        for stream in (False, True):
            ref, got = (encode(program, out / "output.flac", layout, samples, options, stream)
                        for program in (stock, checked))
            if ref != got:
                raise RuntimeError(f"{name} {'pipe' if stream else 'file'} differs")
            blocks, audio = metadata(got)
            if padding is None:
                assert not blocks
            else:
                assert (blocks[0][0], len(blocks[0][1]), blocks[1][0]) == (0, 34, 4)
                assert [len(p) for kind,p in blocks if kind == 1] == ([padding] if padding else [])
                total = int.from_bytes(blocks[0][1][10:18], "big") & ((1 << 36) - 1)
                assert total == (0 if stream else 4609), (name, stream, total)
            assert audio[:2] == b"\xff\xf8"
            rows.append({"case": name, "sink": "pipe" if stream else "file", "bytes": len(got)})
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    print(json.dumps(exercise(a.stock, a.checked, a.out), indent=2))
