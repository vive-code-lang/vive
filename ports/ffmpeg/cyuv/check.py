"""Run upstream FATE and check both AVI films, packet edges and retained decoder frames."""
import argparse
import json
from pathlib import Path
import subprocess

from build import GROUPS
from frame_cases import build_client, run as frame_cases
from pixels import FILMS, packet_bytes, pixels


def run_command(argv, attached, output):
    result = subprocess.run(argv, input=attached, capture_output=True)
    output.with_suffix(".stdout").write_bytes(result.stdout)
    output.with_suffix(".stderr").write_bytes(result.stderr)
    return result


def codec_member(build, selected, local):
    unit = build / "libavcodec/cyuv.o"
    library = build / "libavcodec/libavcodec.a"
    assert subprocess.check_output(["ar", "p", library, unit.name]) == unit.read_bytes()
    undefined = subprocess.check_output(["nm", "-u", unit], text=True)
    checked = sorted(line.split()[-1] for line in undefined.splitlines() if " U vive_cyuv_" in line)
    expected = sorted("vive_" + name for name in GROUPS["cyuv.vive"]) if selected and not local else []
    assert checked == expected, (checked, expected)
    definitions = subprocess.check_output(["nm", "-g", "--defined-only", unit], text=True)
    assert " ff_aura_decoder" in definitions and " ff_cyuv_decoder" in definitions
    config = (build / "config.h").read_text()
    assert ("#define CONFIG_LIBVIVE_CYUV 1" in config) == selected
    if selected:
        dependencies = unit.with_suffix(".d").read_text()
        assert "cyuv_adapter.h" in dependencies
        assert ("cyuv_adapter_exports/checked.h" in dependencies) == local
    return {"member": "libavcodec/libavcodec.a(cyuv.o)", "checked_imports": checked,
            "registered": ["aura", "cyuv"], "local_definitions": bool(selected and local)}


def original_fate(build, samples):
    targets = ("auravision-v1", "cyuv")
    subprocess.run(["make", "-j1", "SAMPLES=" + str(samples), *("fate-" + t for t in targets)],
                   cwd=build, check=True)
    for target in targets:
        assert (build / "tests/data/fate" / (target + ".rep")).read_text() == target + ":0::\n"
    return list(targets)


def check_movies(build, samples, output):
    output.mkdir()
    rows = []
    for codec, (relative, width, height, complete_count) in FILMS.items():
        film = samples / relative
        for mode in ("file", "pipe"):
            here = output / (codec + "-" + mode)
            here.mkdir()
            source = film if mode == "file" else "pipe:0"
            attached = None if mode == "file" else film.read_bytes()
            args = ["-v", "error", "-f", "avi", "-i", source]
            probe = run_command([build / "ffprobe", *args, "-select_streams", "v:0", "-show_streams",
                                 "-show_packets", "-show_data", "-show_entries",
                                 "stream=codec_name,width,height,pix_fmt:packet=size,data", "-of", "json"],
                                attached, here / "probe")
            assert probe.returncode == 0
            stream, packets = packet_bytes(json.loads(probe.stdout))
            assert (stream["codec_name"], stream["width"], stream["height"], stream["pix_fmt"]) == (
                codec, width, height, "yuv411p")
            complete = packets[:complete_count]
            assert len(complete) == complete_count
            truncated = [len(p) for p in packets[complete_count:]]
            assert truncated == ([13984] if codec == "aura" else [])
            expected = b"".join(pixels(codec, width, height, p) for p in complete)
            args = ["-nostdin", "-threads", "1", *args, "-map", "0:v:0", "-an", "-fps_mode", "passthrough",
                    "-threads", "1", "-c:v", "rawvideo", "-pix_fmt", "yuv411p", "-f", "rawvideo", "pipe:1"]
            normal = run_command([build / "ffmpeg", *args], attached, here / "decode")
            fatal = run_command([build / "ffmpeg", "-xerror", *args], attached, here / "fatal")
            assert normal.returncode == 0 and fatal.returncode == (183 if truncated else 0)
            assert normal.stdout == fatal.stdout == expected, (codec, mode)
            if truncated:
                assert b"13984 bytes when 14448 were expected" in normal.stderr
            for edge, packet in (("first", packets[0]), ("last", packets[-1])):
                file = output / f"{codec}-{edge}.packet"
                if mode == "file":
                    file.write_bytes(packet)
                else:
                    assert file.read_bytes() == packet
            rows.append({"codec": codec, "transport": mode, "packets": len(packets), "frames": complete_count,
                         "last_packet": len(packets[-1]), "pixel_bytes": len(expected), "fatal": fatal.returncode})
    return rows


def main(args):
    args.out.mkdir()
    result = {}
    for arm in ("stock", "vive"):
        build = args.build / arm
        out = args.out / arm
        out.mkdir()
        member = codec_member(build, arm == "vive", args.local_exports)
        fate = original_fate(build, args.samples)
        movies = check_movies(build, args.samples, out / "films")
        frames = frame_cases(build, arm, out / "films", out / "frames")
        resident = out / "resident"
        build_client(build, "resident.c", resident)
        repeated = {}
        for codec, (relative, _, _, count) in FILMS.items():
            golden = out / "films" / (codec + "-file") / "decode.stdout"
            proof = run_command([resident, args.samples / relative, golden, "8", "proof"], None, out / (codec + "-resident"))
            assert proof.returncode == 0
            witness = json.loads(proof.stdout)
            assert witness["frames"] == count and witness["repeat"] == 8 and witness["elapsed_ns"] == 0
            repeated[codec] = witness
        result[arm] = {"member": member, "fate": fate, "movies": movies, "resident": repeated, "frame_cases": frames,
                       "native_guard_signals": sum(row["status"] < 0 for row in frames)}
    assert result["stock"]["movies"] == result["vive"]["movies"]
    assert [len(row["frame_cases"]) for row in result.values()] == [78, 78]
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print("4 FATE results, 24 film commands and 156 registered frame cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "samples", "out"):
        parser.add_argument("--" + name, type=lambda value: Path(value).resolve(), required=True)
    parser.add_argument("--local-exports", action="store_true")
    main(parser.parse_args())
