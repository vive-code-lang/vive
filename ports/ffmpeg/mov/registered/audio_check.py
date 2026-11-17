"""Compare registered MOV packet, audio configuration and artwork paths with upstream FFmpeg."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile


def observe(command, data=None):
    proc = subprocess.run(command, input=data, capture_output=True)
    return proc.returncode, proc.stdout


def paired(label, commands, data):
    stock, checked = (observe(command, data) for command in commands)
    if stock != checked:
        raise AssertionError(f"{label}: stock {stock[0]}/{len(stock[1])} bytes, "
                             f"registered {checked[0]}/{len(checked[1])} bytes")
    return stock


def compare(path, arms, clients, out):
    result = {}
    for mode in ("file", "pipe"):
        source = str(path) if mode == "file" else "pipe:0"
        data = None if mode == "file" else path.read_bytes()

        def ff(tool, args):
            commands = [[arm / tool, "-v", "error", *args] for arm in arms]
            return paired(f"{path.name}/{mode}/{tool} {args}", commands, data)

        fields = ("stream=index,codec_type,codec_name,codec_tag_string,time_base,channels,channel_layout,"
                  "sample_rate,bits_per_sample,extradata_size,extradata:stream_tags:stream_disposition:"
                  "packet=stream_index,pts,dts,duration,pos,size,flags,data:packet_side_data:format_tags")
        status, output = ff("ffprobe", ["-show_data", "-show_packets", "-show_entries", fields, "-of", "json", source])
        rows = json.loads(output) if status == 0 else {}
        packets = rows.get("packets", [])
        streams = rows.get("streams", [])
        row = dict(probe=status, packets=len(packets), payload_bytes=sum(int(pkt["size"]) for pkt in packets))
        result[mode] = row
        if clients:
            api = {}
            for name, flags in (("lossless", ()), ("packet", ("0",)), ("packet", ("1",))):
                filename = "-" if mode == "pipe" and name == "packet" else source
                status, output = paired(f"{path.name}/{mode}/{name}{flags}",
                                        [[directory / name, *flags, filename] for directory in clients], data)
                api[name + "".join(flags)] = [status, len(output.splitlines())]
            row["avformat"] = api
        tracks = []
        for stream in streams:
            kind = stream.get("codec_type")
            if kind not in ("audio", "video"):
                continue
            select = ["-i", source, "-map", "0:" + str(stream["index"])]
            packet_status, payload = ff("ffmpeg", [*select, "-c", "copy", "-f", "data", "-"])
            codec_args = (["-c:a", "pcm_s16le", "-f", "s16le"] if kind == "audio" else
                          ["-c:v", "rawvideo", "-pix_fmt", "rgb24", "-f", "rawvideo"])
            decode_status, decoded = ff("ffmpeg", [*select, *codec_args, "-"])
            tracks.append(dict(codec=stream.get("codec_name"), attached=stream["disposition"]["attached_pic"],
                               extract=[packet_status, len(payload)], decode=[decode_status, len(decoded)]))
        row["tracks"] = tracks
        ext = "mov" if path.suffix == ".mov" else "mp4"
        outputs = [out / f"{path.name}-{mode}-{i}.{ext}" for i in range(2)]
        commands = [[arm / "ffmpeg", "-v", "error", "-y", "-i", source, "-map", "0", "-c", "copy",
                     "-strict", "experimental", "-fflags", "+bitexact", "-f", ext, target]
                    for arm, target in zip(arms, outputs)]
        remux, _ = paired(f"{path.name}/{mode}/remux", commands, data)
        movies = [target.read_bytes() if target.exists() else None for target in outputs]
        assert movies[0] == movies[1], (path.name, mode, "remux bytes")
        row["remux"] = [remux, len(movies[0]) if movies[0] is not None else None]
    return path.name, result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True)
    parser.add_argument("--clients", type=Path, nargs=2, metavar=("STOCK", "CHECKED"),
                        help="Directories containing packet and lossless public AVFormat clients")
    parser.add_argument("movies", nargs="+", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor() as pool:
        report = dict(pool.map(lambda movie: compare(movie, (args.stock, args.checked), args.clients,
                                                     Path(directory)), args.movies))
    print(json.dumps(report, indent=2))
