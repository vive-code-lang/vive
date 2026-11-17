"""Compare every decoded plane byte from two registered FFmpeg paths."""
import subprocess


def decoded(program, path):
    return subprocess.Popen([program, "-v", "error", "-nostdin", "-noautorotate", "-i", path, "-map", "0:v:0",
                             "-c:v", "rawvideo", "-fps_mode", "passthrough", "-f", "rawvideo", "pipe:1"],
                            stdout=subprocess.PIPE)


def compare_planes(stock, input_path, checked, output_path):
    total = 0
    with decoded(stock, input_path) as before, decoded(checked, output_path) as after:
        try:
            while True:
                chunk = before.stdout.read(1024 * 1024)
                if chunk != after.stdout.read(1024 * 1024):
                    raise ValueError(f"{input_path.name}: decoded planes differ at or after byte {total}")
                if not chunk:
                    break
                total += len(chunk)
            for process in (before, after):
                if process.wait():
                    raise subprocess.CalledProcessError(process.returncode, process.args)
        finally:
            before.stdout.close()
            after.stdout.close()
    if not total:
        raise ValueError(f"{input_path.name}: no decoded planes")
    return total
