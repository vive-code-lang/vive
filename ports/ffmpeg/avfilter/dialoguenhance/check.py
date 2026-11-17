"""Compare the registered dialoguenhance filter with stock FFmpeg."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import wave


def signal(count, hop, wide, special=False):
    rng = random.Random(20221124)
    fmt = "<dd" if wide else "<ff"
    data = bytearray()
    for i in range(count):
        common = rng.uniform(-0.6, 0.6)
        side = rng.uniform(-0.5, 0.5) * (1 if i // hop % 3 == 0 else 0.05)
        data.extend(struct.pack(fmt, common + side, common - side))
    if special:
        width, fraction = (8, 52) if wide else (4, 23)
        sign = 1 << (8 * width - 1)
        inf = sign - (1 << fraction)
        for offset, bits in enumerate((sign, 1, sign + 1, inf, inf | sign, inf | (1 << (fraction - 1)) | 73, inf | 18)):
            at = (2 * hop + offset) * 2 * width
            data[at:at + width] = bits.to_bytes(width, "little")
    return bytes(data)


def render(exe, data, rate, fmt, graph, output, *, auto=True):
    return subprocess.run([exe, "-hide_banner", "-nostdin", "-v", "error", "-filter_threads", "1",
                           *([] if auto else ["-noauto_conversion_filters"]),
                           "-f", fmt, "-ar", str(rate), "-ac", "2", "-i", "pipe:0", "-af", graph,
                           "-c:a", "pcm_" + fmt, "-f", output, "pipe:1"], input=data, capture_output=True)


def check(stock, selected, recording=None):
    outputs = records = 0
    for rate, effect, hops, tail, special in (
        (44100, "dialoguenhance", 7, 0, False),
        (50000, "dialoguenhance=original=0.375:enhance=2.25:voice=13", 9, 51, False),
        (50001, "dialoguenhance=enable='not(between(n,2,4))'", 8, 1, False),
        (100000, "dialoguenhance=enable=0", 5, 31, False),
        (100001, "dialoguenhance", 0, 1, False),
        (192000, "dialoguenhance=enhance=3", 5, 33, False),
        (44100, "asendcmd=c='0.044 dialoguenhance enhance 0',dialoguenhance=original=0.25", 13, 37, False),
        (48000, "dialoguenhance", 7, 19, True),
    ):
        hop = 2048 if rate > 100000 else 1024 if rate > 50000 else 512
        count = hop * hops + tail
        for wide, fmt in ((False, "f32le"), (True, "f64le")):
            width = 8 if wide else 4
            data = signal(count, hop, wide, special)
            graph = f"asetnsamples=n={hop // 3 + 1}:p=0,asetpts=PTS+31,{effect}"
            for output in (fmt, "framecrc"):
                expected, actual = (render(exe, data, rate, fmt, graph, output) for exe in (stock, selected))
                for run in (expected, actual):
                    if run.returncode:
                        raise ValueError(f"{rate} Hz {fmt} {effect}: {run.stderr.decode()}")
                if expected.stdout != actual.stdout:
                    at = next((i for i, pair in enumerate(zip(expected.stdout, actual.stdout)) if pair[0] != pair[1]),
                              min(len(expected.stdout), len(actual.stdout)))
                    raise ValueError(f"{rate} Hz {fmt} {effect} {output}: byte {at}, sample {at // (3 * width)}, "
                                     f"channel {at // width % 3}, stock {expected.stdout[at:at + width].hex()}, "
                                     f"candidate {actual.stdout[at:at + width].hex()}")
                if output == fmt:
                    if len(actual.stdout) != count * 3 * width:
                        raise ValueError("dialoguenhance changed the stream length or channel count")
                    delay = 3 * hop
                    left_right = b"".join(actual.stdout[i:i + 2 * width]
                                          for i in range(0, len(actual.stdout), 3 * width))
                    if left_right != (bytes(delay * 2 * width) + data)[:len(data)]:
                        raise ValueError("unexpected delay on the stereo channels")
                    center = b"".join(actual.stdout[i:i + width]
                                      for i in range(2 * width, len(actual.stdout), 3 * width))
                    if effect.endswith("enable=0") and any(center):
                        raise ValueError("disabled timeline produced a center signal")
                    if effect.startswith("asendcmd"):
                        unchanged = render(stock, data, rate, fmt, graph.replace(effect, effect.split(",", 1)[1]), fmt)
                        if unchanged.returncode or unchanged.stdout == actual.stdout:
                            raise ValueError("runtime enhancement command did not change output")
                else:
                    rows = [r for r in actual.stdout.splitlines() if r.startswith(b"0,")]
                    if len(rows) != hops + bool(tail):
                        raise ValueError("unexpected hop count")
                    records += len(rows)
                outputs += 1

    data = signal(4096, 512, False)
    failures = (
        ("dialoguenhance=voice=1", True),
        ("aresample=osf=s16p,dialoguenhance,aresample=osf=flt", False),
        ("aresample=osf=fltp:ochl=mono,dialoguenhance,aresample=osf=flt", False),
    )
    for graph, auto in failures:
        stock_run, checked = (render(exe, data, 44100, "f32le", graph, "f32le", auto=auto)
                              for exe in (stock, selected))
        if not stock_run.returncode or stock_run.returncode != checked.returncode or stock_run.stdout or checked.stdout:
            raise ValueError(f"{graph} did not match stock refusal")
    if recording:
        with wave.open(str(recording)) as wav:
            if wav.getnchannels() != 2 or wav.getsampwidth() != 2:
                raise ValueError("the recording must contain signed 16-bit stereo PCM")
            rate = wav.getframerate()
            pcm = wav.readframes(rate)
        for fmt, pack in (("f32le", "<f"), ("f64le", "<d")):
            data = b"".join(struct.pack(pack, sample / 32768) for sample, in struct.iter_unpack("<h", pcm))
            for dest in (fmt, "framecrc"):
                expected, actual = (render(exe, data, rate, fmt, "dialoguenhance", dest) for exe in (stock, selected))
                if expected.returncode or actual.returncode or not expected.stdout or expected.stdout != actual.stdout:
                    raise ValueError(f"{recording} {fmt} {dest}: recording did not match stock")
                if dest == "framecrc":
                    records += sum(line.startswith(b"0,") for line in actual.stdout.splitlines())
                outputs += 1
    print(f"{outputs} identical PCM/FRAMECRC outputs, {records} matching frame records, {len(failures)} matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--recording", type=Path, help="also check the first second of a stereo S16 PCM WAV")
    args = parser.parse_args()
    check(args.stock, args.selected, args.recording)
