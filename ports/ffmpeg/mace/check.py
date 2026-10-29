"""Compare the registered MACE decoders against stock FFmpeg and its QuickTime FATE references."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link

CASES = [(f"mac{ratio}-{layout}", f"surge-{channels}-8-MAC{ratio}.mov")
         for ratio in (3, 6) for channels, layout in ((1, "mono"), (2, "stereo"))]


def build_clients(target, source, output, cc):
    for name in ("actors", "packets"):
        obj = output / (name + ".o")
        subprocess.run([cc, "-O2", "-I", target, "-I", source, "-c", HERE / (name + ".c"),
                        "-o", obj], check=True)
        command = client_link(target)
        command[command.index("ffprobe_g")] = str(output / name)
        command.insert(1, str(obj))
        subprocess.run(command, cwd=target, check=True)


def capture(command, output, input_data=None):
    with output.open("wb") as stream, output.with_suffix(output.suffix + ".err").open("wb") as errors:
        subprocess.run(command, input=input_data, stdout=stream, stderr=errors, check=True)
    return output.read_bytes()


def qualify(build, samples, output, cc):
    output.mkdir(parents=True, exist_ok=True)
    cases = {name: samples / "qt-surge-suite" / movie for name, movie in CASES}
    fate = ["fate-qt-" + name for name in cases]
    report = {"fate_targets": fate, "registered_decoders": ["mace3", "mace6"], "builds": {}}
    subprocess.run(["make", "-j1", "tools/qt-faststart"], cwd=build / "stock", check=True)
    streams = {}
    for name, movie in cases.items():
        moved = output / (name + ".mov")
        subprocess.run([build / "stock/tools/qt-faststart", movie, moved], check=True)
        streams[name] = moved.read_bytes()

    for arm in ("stock", "vive"):
        target, source = build / arm, build / ("src-" + arm)
        dest = output / arm
        dest.mkdir(exist_ok=True)
        subprocess.run(["make", "-j1", "SAMPLES=" + str(samples), *fate], cwd=target, check=True)
        fate_results = {}
        for name in cases:
            receipt = (target / "tests/data/fate" / ("qt-" + name + ".rep")).read_text().strip()
            assert receipt == f"qt-{name}:0::", receipt
            fate_results[name] = receipt
        member = target / "libavcodec/mace.o"
        archived = subprocess.check_output(["ar", "p", target / "libavcodec/libavcodec.a", "mace.o"])
        assert member.read_bytes() == archived
        symbols = subprocess.check_output(["nm", "-u", member], text=True).splitlines()
        imports = sorted(row.split()[-1].lstrip("_") for row in symbols if "vive_mace_" in row)
        config = (target / "config.h").read_text()
        if arm == "vive":
            assert "#define CONFIG_LIBVIVE_MACE 1" in config
            embedded = any(line.startswith("#define VIVE_MACE_LOCAL ")
                           for line in (build / "link/mace_adapter.h").read_text().splitlines())
            expected = [] if embedded else ["vive_mace_channels", "vive_mace_packet", "vive_mace_plane"]
        else:
            expected = []
        assert imports == expected, (arm, imports, expected)
        build_clients(target, source, dest, cc)
        sizes = {}

        def compare(name, command, input_data=None):
            data = capture(command, dest / name, input_data)
            reference = output / "stock" / name
            assert data and (arm == "stock" or data == reference.read_bytes()), (arm, name)
            sizes[name] = len(data)
            return data

        compare("packets.bin", [dest / "packets"])
        for name, movie in cases.items():
            for transport, operand, data in (("file", movie, None), ("pipe", "pipe:0", streams[name])):
                prefix = name + "-" + transport
                pcm = compare(prefix + ".pcm", [target / "ffmpeg", "-nostdin", "-v", "error",
                              "-bitexact", "-i", operand, "-map", "0:a:0", "-af", "aresample",
                              "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], data)
                held = compare(prefix + ".held", [dest / "actors", operand], data)
                compare(prefix + ".json", [target / "ffprobe", "-v", "error", "-show_frames",
                        "-show_packets", "-show_entries",
                        "frame=pts,nb_samples,channels,sample_fmt:packet=pts,dts,duration,size,pos",
                        "-of", "json", operand], data)
                if transport == "pipe":
                    assert pcm == (dest / (name + "-file.pcm")).read_bytes()
                    assert held == (dest / (name + "-file.held")).read_bytes()
        report["builds"][arm] = {"mace_object_bytes": len(archived), "external_mace_imports": imports,
                                 "fate_results": fate_results, "products": sizes}
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True, help="directory containing stock/ and vive/")
    p.add_argument("--samples", type=Path, required=True, help="FATE sample root with qt-surge-suite/")
    p.add_argument("--out", type=Path, required=True, help="keep the original streams and client outputs here")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = p.parse_args()
    result = qualify(args.build.resolve(), args.samples.resolve(), args.out.resolve(), args.cc)
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
