"""Compare the registered libx265 encoder through libavcodec and the FFmpeg CLI."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile


CASES = (
    ("normal", "yuv420p"), ("no-roi", "yuv420p"), ("global", "yuv422p10le"),
    ("no-copy", "yuv444p12le"), ("invalid-roi", "yuv420p"), ("no-buffer", "yuv420p"),
)
FRAME_BYTES = {"yuv420p": 96 * 72 * 3 // 2, "yuv422p10le": 96 * 72 * 4, "yuv444p12le": 96 * 72 * 6}
START_CODE = re.compile(rb"\x00\x00\x00?\x01")


def nals(data):
    return [unit for unit in START_CODE.split(data) if unit]


def sei_messages(unit):
    rbsp = unit[2:].replace(bytes.fromhex("000003"), bytes(2))
    at = 0
    while at < len(rbsp) and rbsp[at] != 0x80:
        values = []
        for _ in range(2):
            value = 0
            while rbsp[at] == 255:
                value += 255
                at += 1
            values.append(value + rbsp[at])
            at += 1
        kind, size = values
        yield kind, rbsp[at:at + size]
        at += size


def packet_summary(transcript, stream, mode):
    lines = transcript.splitlines()
    headers = int(lines[0].split()[1])
    ret, frames, owners, delayed, reordered = map(int, lines[-1].split()[1:])
    summary = dict(status=ret, packets=frames, owners_released=owners, drain_packets=delayed, reordered=reordered)
    if mode in ("invalid-roi", "no-buffer"):
        return summary
    if (mode == "global") != bool(headers):
        raise ValueError(f"{mode}: unexpected global headers size {headers}")
    if headers and not {32, 33, 34} <= {(u[0] >> 1) & 63 for u in nals(stream[:headers])}:
        raise ValueError(f"{mode}: missing VPS/SPS/PPS in global headers")
    at = headers
    types = Counter()
    sizes = []
    keys = disposable = 0
    payloads = []
    for line in lines:
        if line.startswith("packet "):
            _, frame, pts, dts, duration, flags, size, owner = line.split()
            size, flags = int(size), int(flags)
            units = nals(stream[at:at + size])
            at += size
            sizes.append(len(units))
            keys += bool(flags & 1)
            disposable += bool(flags & 0x10)
            nal_types = [(unit[0] >> 1) & 63 for unit in units]
            if bool(flags & 1) != any(16 <= kind <= 21 for kind in nal_types):
                raise ValueError(f"{mode}: key flag disagrees with HEVC NAL types")
            for kind, unit in zip(nal_types, units):
                if kind in (39, 40):
                    payloads.extend(sei_messages(unit))
        elif line.startswith("quality "):
            types[int(line.split()[2])] += 1
    user = [payload[-18:] for kind, payload in payloads if kind == 5 and payload[-18:-2] == b"Vive-x265-uuid-A"]
    expected = [b"Vive-x265-uuid-A" + bytes((i, j)) for i in range(0, frames, 4) for j in (31, 32)]
    caption = bytes.fromhex("b5003147413934034200fc942ffd2361ff")
    captions = [payload for kind, payload in payloads if kind == 4 and payload == caption]
    if at != len(stream) or sorted(user) != expected or len(captions) != len(expected) // 2:
        raise ValueError(f"{mode}: packet boundaries or SEI payloads differ")
    if set(types) != {1, 2, 3} or not keys or not disposable or max(sizes) < 2:
        raise ValueError(f"{mode}: missing key, disposable, I/P/B statistic or multiple-NAL packet")
    return summary | dict(encoded_bytes=len(stream), global_header_bytes=headers, key_packets=keys,
                          disposable_packets=disposable, nals=sum(sizes), quality_types=dict(types),
                          user_sei=len(user), a53_sei=len(captions))


def decoded(build, stream, fmt, frames):
    pixel_format = subprocess.check_output([build / "ffprobe", "-v", "error", "-select_streams", "v:0",
                                            "-show_entries", "stream=pix_fmt", "-of", "csv=p=0", stream],
                                           text=True).strip()
    if pixel_format != fmt:
        raise ValueError(f"{stream}: decoder reported {pixel_format}")
    raw = subprocess.check_output([build / "ffmpeg", "-v", "error", "-xerror", "-i", stream,
                                   "-map", "0:v:0", "-fps_mode", "passthrough", "-c:v", "rawvideo", "-f", "rawvideo", "-"])
    if len(raw) != frames * FRAME_BYTES[fmt]:
        raise ValueError(f"{stream}: incomplete raw output")
    return raw


def cli_roundtrip(stock, candidate, where):
    frames, fmt = 11, "yuv420p"
    source = where / "source.yuv"
    source.write_bytes(bytes((x * 11 + (x >> 6) * 17 + frame * 29) & 255
                             for frame in range(frames) for x in range(FRAME_BYTES[fmt])))
    bitstreams, planes = [], []
    for index, build in enumerate((stock, candidate)):
        mp4 = where / f"encoded-{index}.mp4"
        subprocess.run([build / "ffmpeg", "-v", "error", "-xerror", "-f", "rawvideo",
                        "-video_size", "96x72", "-pixel_format", fmt, "-framerate", "30", "-i", source,
                        "-c:v", "libx265", "-preset", "fast", "-x265-params",
                        "log-level=error:info=0:b-adapt=0:bframes=2:keyint=8:scenecut=0", mp4], check=True)
        bitstreams.append(subprocess.check_output(
            [build / "ffmpeg", "-v", "error", "-i", mp4, "-map", "0:v:0", "-c:v", "copy",
             "-bsf:v", "hevc_mp4toannexb", "-f", "hevc", "-"]))
        planes.append(decoded(build, mp4, fmt, frames))
    if bitstreams[0] != bitstreams[1] or planes[0] != planes[1]:
        raise ValueError("CLI MP4 encode differs")
    return {"frames": frames, "annexb_bytes": len(bitstreams[0]), "decoded_bytes": len(planes[0])}


def compare(stock, candidate):
    report = {}
    with tempfile.TemporaryDirectory() as directory:
        where = Path(directory)
        for mode, fmt in CASES:
            programs = (stock, candidate)
            streams = [where / f"{mode}-{i}.hevc" for i in range(2)]
            transcripts = [subprocess.check_output([b / "x265-public-client", mode, fmt, path], text=True)
                           for b, path in zip(programs, streams)]
            if transcripts[0] != transcripts[1]:
                raise ValueError(f"{mode}: packet properties differ")
            if transcripts[0].startswith("unsupported "):
                report[mode] = {"unsupported": fmt}
                continue
            data = streams[0].read_bytes()
            if data != streams[1].read_bytes():
                raise ValueError(f"{mode}: encoded bytes differ")
            row = packet_summary(transcripts[0], data, mode)
            if row["packets"]:
                planes = [decoded(b, s, fmt, row["packets"]) for b, s in zip(programs, streams)]
                if planes[0] != planes[1]:
                    raise ValueError(f"{mode}: raw planes differ")
                row["decoded_bytes"] = len(planes[0])
            report[mode] = row
        if (where / "normal-0.hevc").read_bytes() == (where / "no-roi-0.hevc").read_bytes():
            raise ValueError("The encoder produced identical output with and without the ROI")
        report["cli_mp4"] = cli_roundtrip(stock, candidate, where)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    print(json.dumps(compare(args.stock.resolve(), args.candidate.resolve()), indent=2))
