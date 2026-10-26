"""Reproduce the descriptor and pathname schedules on the actual macOS CLI."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import re
import select
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
sys.path.insert(0, str(PORT))
from io_alias_check import arguments
from png_check import png


def scheduled(library, operation, watch=None, replacement=None):
    env = {**os.environ, "DYLD_INSERT_LIBRARIES": str(library), "VIVE_IO_SCHEDULE": operation}
    if watch is not None:
        env.update(VIVE_IO_WATCH=str(watch), VIVE_IO_REPLACEMENT=str(replacement))
    return env


def opened(stderr, item):
    match = re.search(rb"IO_OPEN (\d+) (\d+)", stderr)
    assert match and tuple(map(int, match.groups())) == (item.st_dev, item.st_ino), stderr


def retargets(app, files, library, root, fixed):
    rows = []
    for profile, data in files.items():
        for target in ("held", "neighbor"):
            with TemporaryDirectory(dir=root) as temp:
                folder = Path(temp)
                held, neighbor = folder / "held", folder / "neighbor"
                held.write_bytes(data)
                neighbor.write_bytes(b"alternate contents")
                watch = folder / ("frame-0.png" if profile == "image2" else "source")
                watch.symlink_to(held)
                replacement = folder / "replacement"
                replacement.symlink_to(neighbor)
                out = held if target == "held" else neighbor
                if profile == "image2":
                    (folder / "frame-1.png").write_bytes(data)
                    args = ["-i", folder / "frame-%d.png", "-frames:v", "1",
                            "-c:v", "qoi", "-f", "image2pipe", out]
                else:
                    args = arguments(profile, watch, out)
                before = held.stat()
                proc = subprocess.run([app, "-y", "-v", "error", *args], capture_output=True,
                                      env=scheduled(library, "input", watch, replacement))
                opened(proc.stderr, before)
                preserved = held.read_bytes() == data
                rows.append({"profile": profile, "output": target, "status": proc.returncode,
                             "held_preserved": preserved, "original_bytes": len(data),
                             "held_bytes_after": held.stat().st_size, "output_bytes": out.stat().st_size})
                if fixed:
                    assert preserved
                    # The new image2 name is itself a declared member; keep it protected.
                    refusal = target == "held" or profile == "image2"
                    assert bool(proc.returncode) == refusal, (profile, target, proc.stderr)
                    if not refusal:
                        assert out.read_bytes() != b"alternate contents"
    return rows


def sparse(app, data, library, root, fixed):
    rows = []
    for mode in ("unlink", "parent-source", "parent-distinct"):
        with TemporaryDirectory(dir=root) as temp:
            folder = Path(temp)
            images, distinct = folder / "images", folder / "distinct"
            images.mkdir()
            distinct.mkdir()
            for i in (0, 1, 2, 4, 5):
                (images / f"frame-{i}.png").write_bytes(data)
            hole = images / "frame-3.png"
            args = ["-y", "-v", "error", "-i", images / "frame-%d.png",
                    "-frames:v", "1", "-c:v", "qoi", "-f", "image2pipe"]
            if mode == "unlink":
                replacement = folder / "replacement"
                contents = b"keep this replacement directory entry"
                replacement.write_bytes(contents)
                with replacement.open("rb") as held:
                    proc = subprocess.run([app, *args, hole], capture_output=True,
                                          env=scheduled(library, "unlink", hole, replacement))
                    row = {"mode": mode, "status": proc.returncode, "hole_absent": not hole.exists(),
                           "replacement_exists": replacement.exists(), "replacement_links": os.fstat(held.fileno()).st_nlink,
                           "cleanup_called": b"IO_REPLACED_BEFORE_UNLINK" in proc.stderr}
                    assert held.read() == contents
                if fixed:
                    assert proc.returncode and row["hole_absent"] and row["replacement_links"] == 1
                    assert row["replacement_exists"] and not row["cleanup_called"]
            else:
                if not fixed:
                    continue  # The baseline opens the whole pathname without an openat parent.
                original, moved = (images, distinct) if mode == "parent-source" else (distinct, images)
                watch, replacement = folder / "alias", folder / "replacement"
                watch.symlink_to(original, target_is_directory=True)
                replacement.symlink_to(moved, target_is_directory=True)
                proc = subprocess.run([app, *args, watch / hole.name], capture_output=True,
                                      env=scheduled(library, "parent", watch, replacement))
                opened(proc.stderr, original.stat())
                distinct_written = (distinct / hole.name).is_file()
                row = {"mode": mode, "status": proc.returncode, "hole_absent": not hole.exists(),
                       "distinct_directory_written": distinct_written}
                assert row["hole_absent"] and distinct_written == (original == distinct)
                assert bool(proc.returncode) == (original == images)
            rows.append(row)
    return rows


def read_retries(app, stock, y4m, library, root):
    rows = []
    for reason in ("EINTR", "EAGAIN"):
        read_fd, write_fd = os.pipe()
        if reason == "EAGAIN":
            os.set_blocking(read_fd, False)
        out = root / f"retry-{reason}.mkv"
        args = arguments("encode", "pipe:0", out)
        args[args.index("-frames:v") + 1] = "4"
        with os.fdopen(read_fd, "rb") as source, os.fdopen(write_fd, "wb") as writer:
            with subprocess.Popen([app, "-y", "-v", "error", *args], stdin=source, stderr=subprocess.PIPE,
                                  env=scheduled(library, "read")) as proc, ExitStack() as cleanup:
                cleanup.callback(lambda: proc.kill() if proc.poll() is None else None)
                trace = bytearray()

                def await_token(token):
                    deadline = time.monotonic() + 5
                    while token not in trace:
                        remaining = deadline - time.monotonic()
                        assert remaining > 0 and select.select([proc.stderr], [], [], remaining)[0], trace
                        chunk = os.read(proc.stderr.fileno(), 4096)
                        assert chunk, trace
                        trace.extend(chunk)

                await_token(b"IO_WAITING")
                if reason == "EINTR":
                    time.sleep(0.03)  # Let the observed libc read enter the kernel before delivering the signal.
                    os.kill(proc.pid, signal.SIGUSR1)
                await_token(f"IO_{reason}".encode())
                writer.write(y4m)
                writer.flush()
                assert proc.wait(timeout=5) == 0, trace
        count = int(subprocess.check_output([stock / "ffprobe", "-v", "error", "-count_packets", "-show_entries",
                                             "stream=nb_read_packets", "-of", "csv=p=0", out]))
        assert count == 4
        rows.append({"actual_read_errno": reason, "packets": count, "status": 0})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--app", required=True, type=Path)
    parser.add_argument("--stock-build", required=True, type=Path)
    parser.add_argument("--baseline", type=Path, help="optional older executable; its destructive cases use only temporary files")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if sys.platform != "darwin":
        parser.error("this replay uses macOS dyld interposition")
    stock = args.stock_build.resolve()
    y4m = b"YUV4MPEG2 W32 H24 F25:1 Ip A1:1 C420jpeg\n" + b"".join(
        b"FRAME\n" + bytes([40 + i]) * 768 + bytes([90]) * 192 + bytes([170]) * 192 for i in range(4))
    mkv = subprocess.check_output([stock / "ffmpeg", "-v", "error", "-i", "pipe:0", "-c:v", "mpeg4",
                                   "-threads", "1", "-f", "matroska", "pipe:1"], input=y4m)
    image, _, _, _ = png(4, 3, 2, 8, 0, 0, 7)
    files = {"encode": y4m, "decode": mkv, "remux": mkv, "image2": image}
    report = {}
    with TemporaryDirectory(prefix="vive-avio-race-") as temp:
        root = Path(temp)
        library = root / "schedule.dylib"
        subprocess.run([os.environ.get("CC", "cc"), "-dynamiclib", HERE / "schedule.c", "-o", library], check=True)
        for name, app in (("baseline", args.baseline), ("selected", args.app)):
            if app is None:
                continue
            app = app.resolve()
            report[name] = {"actual_input_retarget": retargets(app, files, library, root, name == "selected"),
                            "output_schedule": sparse(app, image, library, root, name == "selected"),
                            "native_reads": read_retries(app, stock, y4m, library, root)}
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print("Selected binary preserved all four opened inputs, both parent schedules and the replacement entry; "
          "the encoder finished after real EINTR and EAGAIN.")


if __name__ == "__main__":
    main()
