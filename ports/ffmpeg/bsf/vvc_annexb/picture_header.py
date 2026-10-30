"""Move a genuine picture header to the start of an input packet and decode the resulting stream."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.annexb_controls import actual_config
from bsf.vvc_annexb.check import START, send, units


def input_nals(probe, film, width):
    data = subprocess.check_output([probe, "-v", "error", "-select_streams", "v:0", "-show_entries",
                                    "packet=data", "-show_data", "-of", "json", film])
    packets = []
    for packet in json.loads(data)["packets"]:
        hexes = [line.split(": ", 1)[1].split("  ", 1)[0] for line in packet["data"].splitlines() if line]
        raw = bytes.fromhex("".join(hexes))
        position = 0
        nals = []
        while position < len(raw):
            n = int.from_bytes(raw[position:position+width], "big")
            position += width
            assert n >= 2 and position+n <= len(raw)
            nals.append(raw[position:position+n])
            position += n
        packets.append(nals)
    return packets


def grade(build, public, film, work):
    probe = build/"stock/ffprobe"
    config = actual_config(probe, film)
    width = 1+((config[0] >> 1) & 3)
    original = input_nals(probe, film, width)
    types = [[n[1] >> 3 for n in packet] for packet in original]
    index, header = next((i, ks.index(19)) for i, ks in enumerate(types)
                         if 19 in ks and any(7 <= k <= 11 for k in ks))
    split = original[:index]+[original[index][:header], original[index][header:]]+original[index+1:]
    wires, planes = [], []
    result = dict(source=film.name, packet=index+1, original_nal_types=types[index], split_index=header)
    for label, packets in (("original", original), ("before_picture_header", split)):
        ops = [op for ns in packets for op in (send(units(width, ns)), "R")]+["E", "R", "X", "L"]
        traces = [subprocess.check_output([public/("client-"+arm), config.hex(), *ops]) for arm in ("stock", "vive")]
        assert traces[0] == traces[1]
        records = [row.split("\t") for row in traces[0].decode().splitlines()]
        extra = bytes.fromhex(next(row[1] for row in records if row[0] == "C"))
        outputs = [bytes.fromhex(row[13]) for row in records if row[0] == "P"]
        if label == "before_picture_header":
            assert outputs[index+1] == extra+b"".join(START+n for n in original[index][header:])
        wires.append(b"".join(outputs))
        wire = work/(label+".vvc")
        wire.write_bytes(wires[-1])
        decoded = [subprocess.check_output([build/arm/"ffmpeg", "-threads", "1", "-v", "error", "-i", wire,
                                          "-map", "0:v:0", "-fps_mode", "passthrough", "-threads:v", "1",
                                          "-f", "rawvideo", "pipe:1"]) for arm in ("stock", "vive")]
        assert decoded[0] == decoded[1] and decoded[0]
        planes.append(decoded[0])
        result[label] = dict(output_packet_sizes=list(map(len, outputs)), annex_bytes=len(wires[-1]),
                             decoded_bytes=len(planes[-1]), header_bytes=len(extra))
    assert wires[0] != wires[1] and planes[0] == planes[1]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "public", "film", "work"):
        parser.add_argument("--"+name, type=Path, required=True)
    opts = parser.parse_args()
    work = opts.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    result = grade(opts.build.resolve(), opts.public.resolve(), opts.film.resolve(), work)
    (work/"picture-header.json").write_text(json.dumps(result, indent=2)+"\n")
    print(result)
