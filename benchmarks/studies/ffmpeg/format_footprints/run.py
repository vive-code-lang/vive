"""Measure the registered Mach-O or ELF format product and exercise its original public caller."""
from contextlib import nullcontext
import json
import lzma
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import image2
import prepare


def run(args, data=None):
    return subprocess.run(args, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout


def defined_symbols(path):
    return {line.split()[-1] for line in run(["nm", "--defined-only", path]).decode().splitlines() if line.strip()}


def imagepipe(builds, source, scratch):
    selected, stock = builds / "vive", builds / "stock"
    obj, provider = selected / "libavformat/img2dec.o", builds / "link/libvive_imagepipe.a"
    section = next(line.split() for line in run(["objdump", "-h", obj]).decode().splitlines() if re.match(r"\s*\d+\s+\.text\s+", line))
    imports = sorted({line.split()[-1] for line in run(["nm", "-u", obj]).decode().splitlines()
                      if line.split() and line.split()[-1].startswith("vive_imagepipe_")})
    original = json.loads((source / "ports/ffmpeg/imagepipe/qualification.json").read_text())
    named = {name + "_pipe" for name in original["imagepipe_names"]}
    registered = set(image2.listing(selected / "ffmpeg")["demuxers"])
    if not named.union(original["native_controls"]) <= registered or len(imports) != 35:
        raise ValueError("the historical imagepipe demuxers or their provider imports are missing")
    if run(["ar", "-p", selected / "libavformat/libavformat.a", "img2dec.o"]) != obj.read_bytes():
        raise ValueError("the registered imagepipe archive does not contain the measured object")
    adapter = original["ordinary_lgpl_configure_and_import"]["archive_defined_by_original_adapter"]
    if not set(adapter) <= defined_symbols(obj):
        raise ValueError("the imagepipe AVFormat adapter definitions are missing")
    for program in ("ffmpeg_g", "ffprobe_g"):
        if not set(imports) <= defined_symbols(selected / program):
            raise ValueError(f"the {program} imagepipe providers were not linked")
    if "#define CONFIG_VERSION3 0" not in (selected / "config.h").read_text():
        raise ValueError("the recorded imagepipe footprint uses the ordinary LGPL configuration")
    rgb = bytes((x * 19 + y * 23 + c * 67) & 255 for y in range(48) for x in range(64) for c in range(3))
    png = run([stock / "ffmpeg", "-nostdin", "-v", "error", "-threads", "1", "-f", "rawvideo",
               "-pixel_format", "rgb24", "-video_size", "64x48", "-i", "pipe:0", "-frames:v", "1",
               "-threads", "1", "-c:v", "png", "-f", "image2pipe", "pipe:1"], rgb)
    path = scratch / "pattern.png"
    path.write_bytes(png)
    observations = []
    for arm, sdk in (("stock", stock), ("checked", selected)):
        for route, name, data in (("file", str(path), None), ("stdin", "pipe:0", png)):
            row = json.loads(run([sdk / "ffprobe", "-v", "error", "-f", "png_pipe", "-i", name,
                                  "-show_packets", "-show_data", "-show_entries", "packet=size,data", "-of", "json"], data))["packets"]
            if len(row) != 1:
                raise ValueError(f"{arm} {route} returned {len(row)} PNG packets")
            packet = b"".join(bytes.fromhex(line.partition(":")[2].strip().split("  ")[0])
                              for line in row[0]["data"].splitlines() if ":" in line)
            pixels = run([sdk / "ffmpeg", "-v", "error", "-f", "png_pipe", "-i", name,
                          "-map", "0:v:0", "-pix_fmt", "rgb24", "-f", "rawvideo", "pipe:1"], data)
            if packet != png or pixels != rgb:
                raise ValueError(f"{arm} {route} changed the original packet or pixels")
            (scratch / f"{arm}-{route}.png").write_bytes(packet)
            (scratch / f"{arm}-{route}.rgb24").write_bytes(pixels)
            observations.append({"arm": arm, "route": route, "packet_bytes": len(packet), "rgb24_bytes": len(pixels)})
    generated = sorted((builds / "link").glob("*.c"))
    reexports = {}
    for profile in ("normal", "checked"):
        directory = builds / "portability" / profile
        library = directory / "libvive_imagepipe.a"
        members = run(["ar", "t", library]).decode().splitlines()
        if len(generated) != 37 or len(members) != len(generated):
            raise ValueError(f"incomplete {profile} imagepipe provider archive")
        for unit in generated:
            if (directory / unit.name).read_bytes() != unit.read_bytes():
                raise ValueError(f"{profile} reissued a different {unit.name}")
        reexports[profile] = {"generated_units": len(generated), "archive_bytes": library.stat().st_size}
    if (builds / "portability/normal/libvive_imagepipe.a").read_bytes() != provider.read_bytes():
        raise ValueError("the public normal re-export differs from the linked provider archive")
    if "__asan_init" not in run(["nm", "-u", builds / "portability/checked/libvive_imagepipe.a"]).decode():
        raise ValueError("the checked portability archive lacks address-sanitizer instrumentation")
    return {"registered_img2dec_text_bytes": int(section[2], 16), "provider_archive_bytes": provider.stat().st_size,
            "portability_reexports": reexports,
            "img2dec_provider_imports": imports, "named_demuxers": len(named), "native_controls": original["native_controls"],
            "ordinary_lgpl_version3": False, "observations": observations}


def mov(profile, builds, stock, source, scratch):
    sys.path.insert(0, str(source / "ports/ffmpeg/mov"))
    from check import lines, public_args, stock_records
    body = lzma.decompress((HERE / "fixtures/video.mp4.xz").read_bytes())
    file = scratch / "video.mp4"
    file.write_bytes(body)
    products = {"helper": builds / "vive-mov"} if profile == "mov-helper" else {
        arm: builds / arm / "vive-ffmpeg" for arm in ("native", "linked")}
    observations = []
    for route, name, data in (("file", str(file), None), ("stdin", "pipe:0", body)):
        streams, packets, blobs, _ = stock_records(stock / "ffprobe", file, data)
        args = public_args(name, "0:0", "data")
        expected = b"".join(blobs)
        reference = run([stock / "ffmpeg", *args], data)
        (scratch / f"stock-{route}.data").write_bytes(reference)
        if reference != expected:
            raise ValueError(f"stock MOV {route} stream copy differs from the complete packet tape")
        for arm, exe in products.items():
            if arm == "helper":
                probe = run([exe, "--probe", "-" if data is not None else name], data)
                (scratch / f"helper-{route}.tsv").write_bytes(probe)
                if lines(probe) != streams + packets:
                    raise ValueError(f"the MOV {route} helper returned different packet fields")
            actual = run([exe, *args], data)
            (scratch / f"{arm}-{route}.data").write_bytes(actual)
            if actual != expected:
                raise ValueError(f"the {arm} MOV {route} copy differs from stock")
            observations.append({"arm": arm, "route": route, "streams": len(streams),
                                 "packets": len(packets), "packet_bytes": len(expected)})
    profiles = {}
    for arm, exe in products.items():
        dynamic = run(["readelf", "-d", exe]).decode()
        profiles[arm] = {"elf_bytes": exe.stat().st_size,
                         "needed": re.findall(r"\(NEEDED\).*?\[(.*?)\]", dynamic)}
    return {"profiles": profiles, "fixture_bytes": len(body), "observations": observations}


def main():
    p = prepare.arguments()
    p.add_argument("--builds", type=Path, help="use an already prepared product directory")
    p.add_argument("--stock", type=Path, help="prepared builtin stock FFmpeg 8.1.1 packet oracle")
    p.add_argument("--output", type=Path)
    p.add_argument("--witnesses", type=Path, help="retain the complete packet, pixel or descriptor observations")
    args = p.parse_args()
    if args.stage_only:
        print(prepare.build(args.profile, args))
        return
    required = "Darwin" if args.profile == "image2" else "Linux"
    if platform.system() != required:
        p.error(f"the recorded {args.profile} product uses {required} {('Mach-O' if required == 'Darwin' else 'ELF')}")
    cache = args.cache.resolve()
    source = prepare.stage(args.profile, args.repo, cache)
    builds = args.builds.resolve() if args.builds else cache / "products" / args.profile
    if not args.builds and not (builds / "build.json").exists():
        prepare.build(args.profile, args)
    with (nullcontext(args.witnesses) if args.witnesses else tempfile.TemporaryDirectory()) as tmp:
        scratch = Path(tmp)
        scratch.mkdir(parents=True, exist_ok=True)
        if args.profile == "image2":
            result = image2.observe(builds, source, scratch, args.cc)
        elif args.profile == "imagepipe":
            result = imagepipe(builds, source, scratch)
        else:
            stock = args.stock.resolve() if args.stock else prepare.builtin_ffmpeg(args)
            result = mov(args.profile, builds, stock, source, scratch)
    result.update({"profile": args.profile, "system": platform.platform(), "architecture": platform.machine(),
                   "host_compiler": run([args.cc, "--version"]).decode().splitlines()[0]})
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
