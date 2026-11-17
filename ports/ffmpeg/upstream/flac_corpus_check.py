"""Compare two registered FLAC decoders on the IETF CELLAR flac-test-files corpus.

Supply the stock and Surface-enabled ffmpeg executables and an extracted test
tree. The reference set used for the port is aa7b0c6cf32994c106ae517a08134c28a96ff5b2.
"""
import argparse
from contextlib import ExitStack
import json
import re
from pathlib import Path
import subprocess
import tempfile


def compare(stock, vive, path, flags):
    args = ["-nostdin", "-v", "error", "-threads", "1", *flags, "-i", path,
            "-map", "0:a:0", "-c:a", "pcm_s32le", "-f", "s32le", "pipe:1"]
    with ExitStack() as stack:
        processes, logs = [], []
        for exe in (stock, vive):
            log = stack.enter_context(tempfile.TemporaryFile())
            logs.append(log)
            processes.append(stack.enter_context(subprocess.Popen(
                [exe, *args], stdout=subprocess.PIPE, stderr=log)))
        size = 0
        while True:
            a, b = (proc.stdout.read(65536) for proc in processes)
            if a != b:
                for proc in processes:
                    proc.kill()
                index = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f"{path} {flags}: decoded PCM differs at byte {size + index}")
            size += len(a)
            if not a:
                break
        stock_code, vive_code = (proc.wait() for proc in processes)
        if stock_code != vive_code:
            for log in logs:
                log.seek(0)
            raise ValueError(f"{path} {flags}: stock exited {stock_code}, Vive exited {vive_code}\n"
                             + "\n".join(log.read().decode(errors="replace") for log in logs))
        messages = []
        for log in logs:
            log.seek(0)
            messages.append([text for line in log for text in re.findall(rb"^\[flac @ [^]]+\] (.*)", line)])
        if messages[0] != messages[1]:
            raise ValueError(f"{path} {flags}: decoder diagnostics differ: {messages!r}")
        return dict(status=stock_code, pcm_bytes=size, decoder_messages=len(messages[0]))


def check(stock, vive, corpus):
    rows = []
    for path in sorted(corpus.rglob("*.flac")):
        strict = ["-xerror", "-err_detect", "crccheck+explode"]
        for flags in ([[], strict] if path.parent.name == "faulty" else [[]]):
            result = compare(stock, vive, path, flags)
            rows.append(dict(file=str(path.relative_to(corpus)), strict=bool(flags), **result))
    if not rows:
        raise ValueError(f"{corpus} contains no FLAC files")
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "corpus"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    rows = check(args.stock.resolve(), args.vive.resolve(), args.corpus.resolve())
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} registered FLAC comparisons passed across {len({r['file'] for r in rows})} files")
