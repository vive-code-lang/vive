"""Compare the registered LCEVC video filter with FFmpeg and the real decoder SDK."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from avfilter.lcevc.build import ROOTS
from h26x.tests.lcevc_sdk import seeded_cli, seeded_objects
from qoi_upstream_check import link_line
from upstream.registered_client import registered_object

HOOKS = ("LCEVC_CreateDecoder", "LCEVC_ConfigureDecoderInt", "LCEVC_InitializeDecoder",
         "LCEVC_FlushDecoder", "LCEVC_SynchronizeDecoder",
         "LCEVC_AllocPictureExternal", "LCEVC_FreePicture", "LCEVC_SendDecoderEnhancementData", "LCEVC_SendDecoderBase",
         "LCEVC_SendDecoderPicture", "LCEVC_ReceiveDecoderPicture", "LCEVC_GetPictureDesc",
         "LCEVC_DestroyDecoder", "ff_inlink_consume_frame", "ff_filter_frame", "av_frame_free",
         "av_frame_copy_props")


def command(program, clip, mux, decoder=None, graph="lcevc", *, shifted=False, frames=None):
    args = [program, "-hide_banner", "-nostdin", "-v", "error", "-export_side_data", "+enhancements",
            "-threads", "1"]
    if decoder:
        args += ["-c:v", decoder]
    if shifted:
        # The SDK also seeds a slice from its frame timestamp. A zero seed
        # falls back to wall time even when the global dither seed is fixed.
        args += ["-copyts", "-itsoffset", "900"]
    selection = ["-frames:v", str(frames)] if frames else []
    return [*args, "-i", clip, "-map", "0:v:0", "-vf", graph, *selection, "-c:v", "rawvideo",
            "-threads:v", "1", "-fps_mode", "passthrough", "-f", mux, "pipe:1"]


def instrument(build, tmp):
    rel = Path("libavfilter/vf_lcevc.c")
    flags = [f"-D{fn}=probe_{fn}" for fn in HOOKS]
    objects = [registered_object(build, rel, build / "src" / rel, tmp / "filter.o", *flags),
               registered_object(build, rel, HERE / "faults.c", tmp / "faults.o")]
    executable = tmp / "ffmpeg-faults"
    args = link_line(build)
    args[1:1] = objects
    args[args.index("-o") + 1] = executable
    subprocess.run(args, cwd=build, check=True)
    return executable


def group_client(build, work):
    obj, exe = work / "group.o", work / "group"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    "-c", HERE / "group.c", "-o", obj], check=True)
    args = [a for a in link_line(build) if not a.endswith(".o")]
    args[1:1] = [obj, *seeded_objects(build, work, "group", include_filter=True)]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def media(stock, checked, programs, samples, av1_decoder):
    roots = {"vive_" + n for n in ROOTS}
    for build, required in ((stock, set()), (checked, roots)):
        imports = {word.lstrip("_") for word in subprocess.check_output(
            ["nm", "-u", build / "libavfilter/vf_lcevc.o"], text=True).split()}
        if imports & roots != required:
            raise ValueError(f"{build} registered the wrong LCEVC implementation")
    clips = [samples] if samples.is_file() else sorted(samples.glob("*.ts"))
    if samples.is_dir() and av1_decoder:
        clips += sorted(samples.glob("*.mkv"))
    if not clips:
        raise ValueError(f"no LCEVC conformance streams in {samples}")
    for clip in clips:
        decoder = av1_decoder if clip.suffix == ".mkv" else None
        yuv, crc = [tuple(subprocess.check_output(command(exe, clip, mux, decoder, shifted=True))
                          for exe in programs) for mux in ("rawvideo", "framecrc")]
        if not yuv[0] or yuv[0] != yuv[1] or crc[0] != crc[1]:
            raise ValueError(f"{clip.name} pixels or frame metadata differ")
        frames = sum(row.startswith(b"0,") for row in crc[0].splitlines())
        if not frames:
            raise ValueError(f"{clip.name} produced no frames")
        headers, actions = [], []
        for b in (stock, checked):
            cmd = command(b / "ffmpeg", clip, "framecrc", decoder)
            cmd[cmd.index("-v") + 1] = "debug"
            proc = subprocess.run(cmd, capture_output=True, check=True)
            headers.append(proc.stdout)
            actions.append(re.findall(rb"out PTS .*?hasEnhancement (\d+), enhanced (\d+)", proc.stderr))
        if len(actions[0]) != frames or actions[0] != actions[1]:
            raise ValueError(f"{clip.name} SDK enhancement decisions differ")
        # The default SDK derives its dither seed from the running clock.
        # Compare the installed binaries' schedules and geometry as well as
        # the seeded runs' entire output, including every pixel.
        layout = [re.sub(rb", 0x[\da-fA-F]+(?=\n)", b"", h) for h in headers]
        if len(set(layout)) != 1:
            raise ValueError(f"{clip.name} registered output frame metadata differs")
        if "dualTrack" not in clip.name:
            base = subprocess.check_output(command(stock / "ffmpeg", clip, "rawvideo", decoder, "null"))
            if yuv[0] == base or (b"1", b"1") not in actions[0]:
                raise ValueError(f"{clip.name} did not apply enhancement")
        enhanced = actions[0].count((b"1", b"1"))
        print(f"{clip.name}: {frames} frames ({enhanced} enhanced), {len(yuv[0])} plane bytes and timestamps match")

def run(stock, checked, samples, av1_decoder):
    with tempfile.TemporaryDirectory() as temp:
        directories = [Path(temp) / str(i) for i in range(2)]
        for directory in directories:
            directory.mkdir()
        builds = list(zip((stock, checked), directories))
        media(stock, checked, [seeded_cli(b, d) for b, d in builds], samples, av1_decoder)
        if samples.is_file():
            return
        readers = [group_client(b, d) for b, d in builds]
        for clip in sorted(samples.glob("*dualTrack.ts")):
            a, b = (subprocess.check_output([exe, clip]) for exe in readers)
            if len(a) != 30 * 640 * 360 * 3 // 2 or a != b:
                raise ValueError(f"{clip.name} grouped enhancement pixels differ")
            print(f"{clip.name} grouped tracks: 30 enhanced 640x360 frames and {len(a)} plane bytes match")
        base = samples / "L_H264_640x360p_8bit8bit_2D_dd_dualTrack.ts"
        for fmt in ("yuv420p", "yuv420p10le", "nv12", "nv21", "gray", "gray10le"):
            graph = f"format=pix_fmts={fmt},lcevc"
            a, b = (subprocess.check_output(command(build / "ffmpeg", base, "rawvideo", graph=graph, frames=3))
                    for build, _ in builds)
            if not a or a != b:
                raise ValueError(f"{fmt} picture planes or passthrough dimensions differ")
            print(f"{fmt}: {len(a)} bytes passed through the real SDK")
        programs = [instrument(b, d) for b, d in builds]
        clip = samples / "L_H264_640x360p_8bit8bit_2D_dd.ts"
        reference_crc = None
        for failure in ("none", "init-create", "init-option", "enhancement", "again-enhancement", "again-base", "send-output",
                        "again-send-output", "descriptor", "properties", "downstream", "again-output"):
            rows = []
            for program in programs:
                result = subprocess.run(command(program, clip, "framecrc", shifted=True), capture_output=True,
                                        env=os.environ | {"VIVE_LCEVC_FAULT": failure})
                m = re.search(rb"^LCEVC_FAULT ((?:\d+ ){7}\d+)$", result.stderr, re.M)
                if not m:
                    raise ValueError(f"probe {failure} failed before reporting: {result.stderr[-1000:]!r}")
                rows.append((result.returncode, *map(int, m[1].split())))
            print(f"{failure}: stock {rows[0]}, Surface {rows[1]}")
            # The filter can recover if the graph retries an SDK EAGAIN.
            ret, fired, live, sent, doubled, premature, destroyed, lost, invalid_teardown = rows[1]
            if fired != (failure != "none") or live or doubled or premature or lost or invalid_teardown:
                raise ValueError(f"{failure} did not preserve frame ownership")
            if failure.startswith("init-"):
                if not ret or sent or not rows[0][-1]:
                    raise ValueError(f"{failure} did not exercise incomplete decoder teardown")
            elif not destroyed:
                raise ValueError(f"{failure} failed to destroy its decoder")
            if failure == "none" or failure.startswith("again-"):
                if failure == "none":
                    reference_crc = result.stdout
                if ret or sent != 30 or result.stdout != reference_crc:
                    raise ValueError(f"{failure} lost or changed output after retry")
            if failure in ("enhancement", "send-output") and (live or not rows[0][2]):
                raise ValueError(f"{failure} did not release the refused SDK picture")
            if failure in ("descriptor", "properties") and (sent or not rows[0][3] or ret == 0):
                raise ValueError(f"{failure} did not refuse incomplete output")
            if failure == "downstream" and (not rows[0][4] or sent != 1):
                raise ValueError("the receiving filter did not take sole ownership on error")
            if failure == "again-output" and not rows[0][5]:
                raise ValueError("the stock probe did not expose its queued destination")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--av1-decoder", help="also check the AV1 Matroska sample with this software decoder")
    a = p.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.av1_decoder)
