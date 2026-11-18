"""Compare the Snow decoder's entropy, typed records, packet errors and decoded planes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def probe(build, archive, name, exe, companions=()):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / (name + '_check.c')}", f"CHECK_LIB={archive}",
                    f"CHECK_EXTRA_LIBS={' '.join(map(str, companions))}", f"CHECK_OUT={exe}", exe], cwd=build, check=True)
    if name != "packet":
        subprocess.run([exe], check=True)
    return exe


def sample(ffmpeg, folder, fmt, pred, quality):
    shifts = {"yuv420p": 1, "yuv444p": 0, "yuv410p": 2, "gray": 0}
    w, h, frames = 80, 48, 12
    src = bytes(
        ((x - 3 * t) * 5 ^ (y + t) * 7 ^ ((x // 12 + y // 9 + t // 2) & 1) * 81 ^ 19 * p) & 255
        for t in range(frames)
        for p in range(1 if fmt == "gray" else 3)
        for y in range(h >> (shifts[fmt] if p else 0))
        for x in range(w >> (shifts[fmt] if p else 0))
    )
    file = folder / f"{fmt}-{pred}-{quality}.nut"
    subprocess.run([ffmpeg, "-nostdin", "-v", "error", "-f", "rawvideo", "-pixel_format", fmt,
                    "-video_size", f"{w}x{h}", "-framerate", "25", "-i", "pipe:0", "-threads", "1",
                    "-c:v", "snow", "-strict", "-2", "-pix_fmt", fmt, "-pred", str(pred),
                    "-q:v", quality, "-g", "4", "-flags", "+mv4+qpel", "-f", "nut", file], input=src, check=True)
    return file, src if quality == ".001" else None


def packets(stock, candidate, file, case):
    args = [file, *map(str, case)]
    runs = [subprocess.run([exe, *args], check=True, capture_output=True) for exe in (stock, candidate)]
    if runs[0].stdout != runs[1].stdout or runs[0].stderr != runs[1].stderr:
        raise ValueError(f"packet state, picture or side-data differs for {file.name}, {case}: "
                         f"{runs[0].stderr!r}, {runs[1].stderr!r}")
    frames, errors, mvs, keys = map(int, runs[0].stderr.split())
    if case[0] == 0 and (frames != 12 or errors):
        raise ValueError(f"undamaged {file.name} produced {frames} frames and {errors} errors")
    return frames, errors, mvs


def check(stock, candidate, archive, motion_archive=None):
    with TemporaryDirectory(prefix="ffmpeg-snow-decoder-") as tmp, ThreadPoolExecutor() as pool:
        work = Path(tmp)
        if motion_archive is None:
            motion_archive = archive.with_name("libvive_snow_motion.a")
            if not motion_archive.is_file():
                motion_archive = archive.parent.parent / "snow-motion" / motion_archive.name
        unit = [pool.submit(probe, stock, archive, name, work / name,
                            (motion_archive,) if name == "blocks" else ()) for name in ("entropy", "syntax", "blocks")]
        public = [pool.submit(probe, build, archive, "packet", work / name)
                  for build, name in ((stock, "stock-packets"), (candidate, "vive-packets"))]
        modes = (("yuv420p", 0, "4"), ("yuv420p", 1, ".001"), ("yuv444p", 1, "4"),
                 ("yuv410p", 0, "4"), ("gray", 1, ".001"))
        inputs = [pool.submit(sample, stock / "ffmpeg", work, *mode) for mode in modes]
        for job in unit:
            job.result()
        stock_probe, candidate_probe = (job.result() for job in public)
        samples = [job.result() for job in inputs]
        jobs = []
        for file, original in samples:
            for source in (file, "pipe:0"):
                args = ["-nostdin", "-v", "error", "-threads", "1", "-f", "nut", "-i", source,
                        "-fps_mode", "passthrough", "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
                wire = file.read_bytes() if source == "pipe:0" else None
                frames = [subprocess.check_output([ff / "ffmpeg", *args], input=wire) for ff in (stock, candidate)]
                if not frames[0] or frames[0] != frames[1] or (original is not None and frames[0] != original):
                    raise ValueError(f"decoded plane bytes differ for {file.name} over {source}")
            cases = [(damage, 0, 1, cpu) for damage in range(7) for cpu in (0, 1)]
            cases += [(0, debug, export, 0) for debug, export in ((0, 0), (512, 1), (2048, 1))]
            jobs += [pool.submit(packets, stock_probe, candidate_probe, file, case) for case in cases]
        rows = [job.result() for job in jobs]
        decoded, errors, mvs = map(sum, zip(*rows))
        if not errors or not mvs:
            raise ValueError("fixture did not exercise packet rejection and motion-vector export")
        print(f"{len(rows)} Snow packet sequences, {decoded} decoded frames, {errors} packet errors "
              f"and {mvs} motion vectors matched; {len(samples) * 24} CLI file/pipe frames matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--motion-archive", type=Path, help="shared Snow picture library when built separately")
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.archive.resolve(), args.motion_archive)
