"""Execute the original QOA consumer and keep correctness work outside its clock."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import time


def command(ffmpeg, mode, kind, movie, encoded):
    pipe = kind == "stdin"
    input_flags = ["-f", "qoa"] if mode == "packet" else []
    output_flags = ["-ar", "48000", "-ac", "2"] if mode == "stream" else []
    argv = [ffmpeg, "-nostdin", "-v", "error", "-threads", "1", *input_flags,
            "-i", "pipe:0" if pipe else movie, "-map", "0:a:0", "-threads", "1",
            "-c:a", "pcm_s16le", *output_flags, "-f", "s16le", "pipe:1"]
    return subprocess.check_output(argv, input=encoded if pipe else None)


def witness(body):
    sys.stdout.buffer.write(struct.pack(">Q", len(body)))
    sys.stdout.buffer.write(body)


def main():
    action, mode, kind, executable, manifest, output, *paths = sys.argv[1:]
    ffmpeg, output = Path(executable), Path(output)
    original = json.loads(Path(manifest).read_text())["media"]
    inner = kind in ("registered", "multichannel")
    elapsed = packets = samples = endwords = produced = 0
    start = time.monotonic_ns()
    for movie in map(Path, paths):
        encoded = movie.read_bytes() if mode == "stream" or kind == "stdin" else None
        if inner and action == "time":
            fields = subprocess.check_output([ffmpeg.with_name("bench"), "2", movie]).split()
            ns, scalar_samples, count, last = map(int, fields)
            expected = original[movie.stem]
            if count != 2 * expected["frames"] or scalar_samples != 2 * expected["samples"] * expected["channels"]:
                raise ValueError(f"incomplete registered decode of {movie.name}")
            elapsed += ns
            packets += count
            samples += scalar_samples
            endwords += last
            continue
        if kind == "resident":
            trace = subprocess.check_output([ffmpeg.with_name("observe"), movie, "0", "0", "37", "-1", output])
            body = output.read_bytes() if action == "qualify" else None
            produced += output.stat().st_size
        else:
            trace = None
            body = command(ffmpeg, mode, kind, movie, encoded)
            produced += len(body)
        if action == "qualify":
            if mode == "packet" or kind == "resident":
                if hashlib.sha256(body).hexdigest() != original[movie.stem]["pcm_sha256"]:
                    raise ValueError(f"PCM differs from the independent QOA decoder for {movie.name}")
            if trace is not None:
                witness(trace)
            witness(body)
    if action == "time":
        print(json.dumps({"operation_ns":elapsed if inner else time.monotonic_ns()-start,
                          "packets":packets, "scalar_samples":samples, "endwords":endwords,
                          "produced_bytes":produced}))


if __name__ == "__main__":
    main()
