"""Exercise every registered pcm_* encoder and decoder in a single pinned FFmpeg build."""
import argparse
import json
from pathlib import Path
import platform
import random
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from pcm import build as linear_build, check as linear
from pcm.special import build as special_build, check as special
from pcm.disc import check as disc
from avclient import client_link
from reference import REVISION


def registry(build, direction):
    listing = subprocess.check_output([build / "ffmpeg", "-hide_banner", "-" + direction], text=True)
    return sorted(s.split()[1] for s in listing.splitlines() if re.match(r" A[.A-Z]{5} +pcm_", s))


def disc_client(build, out):
    link = client_link(build)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [out, "-std=c11", "-I", build, "-I", (build / "src").resolve(), HERE / "disc/api.c"]
    subprocess.run(link, cwd=build, check=True)
    return out


def previous(clients):
    rows = []
    for name in ("alaw", "mulaw", "s24be"):
        for encode in (False, True):
            direction = "encode" if encode else "decode"
            for ch in (1, 2, 9):
                if name == "s24be":
                    width = 4 if encode else 3
                    rng = random.Random(ch)
                    values = [0, 1, (1 << (width * 8 - 1)) - 1, 1 << (width * 8 - 1), (1 << (width * 8)) - 1] * ch
                    values += [rng.getrandbits(width * 8) for _ in range(233 * ch)]
                else:
                    width = 2 if encode else 1
                    values = list(range(1 << (8 * width))) if ch == 1 else [i % (1 << (8 * width)) for i in range(233 * ch)]
                raw = b"".join(v.to_bytes(width, sys.byteorder if encode else "big") for v in values)
                stock, combined = [linear.call(exe, direction, name, ch, raw) for exe in clients]
                assert stock == combined and stock[1][0:2] == (0, 0), (name, direction)
                assert linear.call(clients[1], direction, name, ch, raw, True) == combined
                rows.append(dict(codec="pcm_" + name, direction=direction, channels=ch, lanes=len(values)))
    return rows


def run(a):
    stock, binary = a.stock.resolve(), a.combined.resolve()
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        names = {}
        for action, extra in (("encoders", special_build.ENCODERS), ("decoders", special_build.DECODERS)):
            expected = sorted("pcm_" + n for n in [*linear_build.PACKED, *linear_build.PLANAR, *extra,
                                                   "alaw", "mulaw", "dvd", "bluray"])
            assert registry(binary, action) == registry(stock, action) == expected
            names[action] = expected

        lc = [linear.client(path, tmp / ("linear-" + label)) for path, label in
              ((stock, "stock"), (a.linear_control.resolve(), "control"), (binary, "combined"))]
        sc = [special.client(path, tmp / ("special-" + label)) for path, label in
              ((stock, "stock"), (a.special_control.resolve(), "control"), (binary, "combined"))]
        ordinary = [linear.registered(n, lc) for n in linear_build.PACKED + linear_build.PLANAR if n != "s24be"]
        prior = previous((lc[0], lc[2]))
        unusual = [special.suite(n, sc) for n in special_build.DECODERS]
        dc = [disc_client(path, tmp / ("disc-" + label)) for path, label in ((stock, "stock"), (binary, "combined"))]
        counts = {k: dict(decode_scenarios=0, encode_scenarios=0, decode_records=0, encode_records=0,
                          bitrate_rejections=0, format_rejections=0) for k in ("dvd", "bluray")}
        disc.dvd_checks(dc, counts)
        disc.bd_checks(dc, counts)
        disc.boundaries(dc, counts)
        # The smallest DVD frame contains the three-byte header and no whole payload block.
        mini = [disc.run(e, "encode", "dvd", [bytes(4)], layout=1, rate=48000, bits=24) for e in dc]
        assert mini[0] == mini[1] and mini[1][0] == bytes.fromhex("0c8080"), mini
        callers = {}
        for unit in ("pcm", "pcm-dvd", "pcm-dvdenc", "pcm-bluray", "pcm-blurayenc"):
            lines = subprocess.check_output(["nm", "-u", binary / "libavcodec" / (unit + ".o")], text=True)
            callers[unit] = sorted(s for s in (l.split()[-1].lstrip("_") for l in lines.splitlines() if l.strip())
                                   if s.startswith("vive_"))
        assert len(callers["pcm"]) == 34
        expected_disc = {"pcm-dvd": ["dvd_decode"], "pcm-dvdenc": ["dvd_encode"],
                         "pcm-bluray": ["bluray_decode"], "pcm-blurayenc": ["bluray_encode"]}
        framing = re.search(r"^#define CONFIG_LIBVIVE_DISC_FRAMING 1$", (binary / "config.h").read_text(), re.M) is not None
        if framing:
            expected_disc["pcm-dvd"] += ["dvd_header", "dvd_receive", "dvd_preserve"]
            expected_disc["pcm-dvdenc"] += ["dvd_config", "dvd_send"]
            expected_disc["pcm-bluray"] += ["bd_header"]
            expected_disc["pcm-blurayenc"] += ["bd_config", "bd_send"]
        for unit, entries in expected_disc.items():
            assert callers[unit] == sorted("vive_" + name for name in entries), (unit, callers[unit], entries)
        result = dict(ffmpeg_revision=REVISION, compiler_revision=a.revision, system=platform.system(),
                      architecture=platform.machine(), disc_framing=framing, registry=names, checked_imports=callers, linear=ordinary,
                      earlier_g711_s24be=prior, special=unusual, disc=counts, short_dvd_packet=mini[1][0].hex())
        a.out.write_text(json.dumps(result, indent=2) + "\n")
    print(f"One FFmpeg ran {len(names['encoders'])} PCM encoders and {len(names['decoders'])} PCM decoders.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True, help="pristine 8.1.1 build with the full PCM codec registry")
    p.add_argument("--combined", type=Path, required=True, help="all five optional PCM features and both test hooks")
    p.add_argument("--linear-control", type=Path, required=True, help="uninstrumented checked linear PCM build")
    p.add_argument("--special-control", type=Path, required=True, help="uninstrumented checked special PCM build")
    p.add_argument("--revision", required=True)
    p.add_argument("--out", type=Path, required=True)
    run(p.parse_args())
