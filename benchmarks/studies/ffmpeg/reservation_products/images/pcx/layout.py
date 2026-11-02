"""Compare held PCX encoder callbacks with the two hot functions at fixed addresses."""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[2]
sys.path.insert(0, str(FFMPEG))
from reservation_products.images.pcx.build import client


def linked(directory, sdk, arm, offset, cc):
    directory.mkdir(parents=True, exist_ok=True)
    source = sdk / arm
    objects = []
    for path, section in ((source / "sdk/libavcodec/pcxenc.o", "pcxhost"),
                          (source / "provider/pcx_pack_line.o", "pcxpack")):
        obj = directory / path.name
        subprocess.run(["objcopy", "--rename-section", ".text=." + section + ",alloc,load,readonly,code,contents",
                        path, obj], check=True)
        objects.append(obj)
    flags = ["-no-pie", "-Wl,--section-start=.pcxhost=" + hex(0xa00000 + offset),
             "-Wl,--section-start=.pcxpack=" + hex(0xb00000 + offset)]
    with (directory / "build.log").open("w") as log:
        client(directory, cc, sdk / "driver", [*objects, source / "provider/libvive_pcx.a", *flags], log)
    binary = directory / "observer"
    symbols = subprocess.check_output(["nm", "-an", binary], text=True).splitlines()
    addresses = {line.split()[-1]: int(line.split()[0], 16) for line in symbols
                 if line.split() and line.split()[-1] in {"pcx_encode_frame", "vive_pcx_pack_line"}}
    return binary, addresses


def encode(exe, output):
    fields = subprocess.check_output([exe, "encode", "rgb24", "640", "96", "8", "0", "8", output],
                                     text=True).split()
    return {"wall_ns": int(fields[-2]), "cpu_ns": int(fields[-1])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE", FFMPEG.parents[2] / ".research-cache/ffmpeg"))
    parser.add_argument("--origin", choices=("git", "official"), default="git")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    sdk = args.cache.resolve() / "historical/reservation-products/pcx" / args.origin
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    stock = out / "stock.bin"
    encode(sdk / "stock/observer", stock)
    reference = stock.read_bytes()
    layouts = {"shipped": {"previous": sdk / "matched-prior/observer", "selected": sdk / "driver/observer"}}
    addresses = {}
    for offset in (0, 16, 32, 48):
        name = "matched-" + str(offset)
        layouts[name], addresses[name] = {}, {}
        for role, source in (("previous", "tuned"), ("selected", "driver")):
            binary, locations = linked(out / name / role, sdk, source, offset, args.cc)
            layouts[name][role], addresses[name][role] = binary, locations
        if addresses[name]["previous"] != addresses[name]["selected"]:
            raise ValueError("linker placed the two functions at different addresses")
    rows = []
    for name, binaries in layouts.items():
        samples = {role: [] for role in binaries}
        for round_no in range(args.rounds + 1):
            order = ("previous", "selected") if round_no % 2 == 0 else ("selected", "previous")
            for role in order:
                packet = out / (name + "-" + role + ".bin")
                clocks = encode(binaries[role], packet)
                if packet.read_bytes() != reference:
                    raise ValueError(f"{name} {role} changed the RGB24 packet")
                if round_no:
                    samples[role].append(clocks)
        ratios = {k: median(a[k] / b[k] for a, b in zip(samples["selected"], samples["previous"]))
                  for k in ("wall_ns", "cpu_ns")}
        rows.append({"layout": name, "addresses": addresses.get(name), "samples": samples,
                     "selected_over_previous": ratios})
    report = {"origin": args.origin, "cpu": args.cpu, "image": [640, 96], "frames_per_process": 8,
              "qualifying_packet_bytes": len(reference), "rows": rows}
    output = json.dumps(report, indent=2) + "\n"
    (out / "report.json").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
