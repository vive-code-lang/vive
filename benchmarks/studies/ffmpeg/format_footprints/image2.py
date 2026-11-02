"""Observe the linked builtin image2 products and their registered AVFormat reads."""
import json
import platform
import subprocess
import sys


def listing(executable):
    result = {}
    for kind in ("decoders", "encoders", "demuxers", "muxers", "filters"):
        table = subprocess.check_output([executable, "-hide_banner", "-" + kind], text=True).split("--\n", 1)[1]
        result[kind] = sorted(line.split()[1] for line in table.splitlines() if line.strip())
    return result


def observe(builds, tools, directory, cc):
    query_path = directory / "image2-queries.json"
    subprocess.run([sys.executable, tools / "ports/ffmpeg/results/io/image2/check.py",
                    "--stock", builds / "stock", "--fixed", builds / "checked",
                    "--prior-hybrid", builds / "prior", "--report", query_path], check=True)
    registries = {}
    profiles = {}
    for arm in ("stock", "checked", "prior"):
        build = builds / arm
        obj = build / "libavformat/img2dec.o"
        archive = build / "libavformat/libavformat.a"
        if subprocess.check_output(["ar", "-p", archive, "img2dec.o"]) != obj.read_bytes():
            raise ValueError(f"{arm}: the linked archive contains a different img2dec.o")
        imports = {s.split()[-1].lstrip("_") for s in subprocess.check_output(["nm", "-u", obj], text=True).splitlines() if s.strip()}
        wanted = {"avio_read", "avio_size", "ff_format_io_close"}
        if not wanted <= imports:
            raise ValueError(f"{arm}: missing image2 I/O imports {wanted - imports}")
        api = {"ff_img_read_packet", "ff_image2_demuxer"}
        for binary in [obj, build / "ffprobe_g", build / "ffmpeg_g"]:
            symbols = {s.split()[-1].lstrip("_") for s in subprocess.check_output(["nm", binary], text=True).splitlines() if s.strip()}
            if not api <= symbols:
                raise ValueError(f"{binary}: missing registered image2 symbols {api - symbols}")
        registries[arm] = listing(build / "ffmpeg")
        profiles[arm] = {
            "img2dec_object_bytes": obj.stat().st_size,
            "libavformat_archive_bytes": archive.stat().st_size,
            "ffmpeg_bytes": (build / "ffmpeg").stat().st_size,
            "ffprobe_bytes": (build / "ffprobe").stat().st_size,
            "img2dec_native_imports": sorted(wanted),
            "registered_symbols": sorted(api),
        }
    if not registries["stock"] == registries["checked"] == registries["prior"]:
        raise ValueError("the builtin registrations differ across products")
    if (builds / "stock/libavformat/img2dec.o").read_bytes() != (builds / "prior/libavformat/img2dec.o").read_bytes():
        raise ValueError("the preceding hybrid reader differs from its upstream stock translation unit")
    return {
        "system": platform.platform(), "architecture": platform.machine(),
        "compiler": subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
        "profiles": profiles, "registered": {k:len(v) for k,v in registries["stock"].items()},
        "queries": json.loads(query_path.read_text())["observations"],
    }
