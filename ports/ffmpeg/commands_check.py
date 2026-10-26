"""Exercise the standalone Vive media commands on a real two-stream MOV."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import compare_bytes, verify_reference
from qtrle_check import movie_frames
from reference import REVISION

FF = ["-nostdin", "-y", "-v", "error", "-xerror", "-threads", "1"]
FIELDS = ("stream_index", "pts", "dts", "duration", "size", "flags")
WIDTH, HEIGHT, FPS, RATE = 37, 11, 11, 8800


def run(*cmd, data=None):
    return subprocess.check_output(cmd, input=data)


def packet_list(exe, path, args, stock):
    opts = ["-v", "error", "-show_packets", "-of", "json", *args]
    if stock:
        opts += ["-show_entries", "packet=" + ",".join(FIELDS) + ":packet_side_data=:packet_tags="]
    rows = json.loads(run(exe, *opts, path))["packets"]
    if stock:
        return [{k: row[k] for k in FIELDS if k in row} for row in rows]
    return rows


def compare_probes(stock, probe, path, *options):
    rows = packet_list(stock / "ffprobe", path, options, True)
    if packet_list(probe, path, options, False) != rows:
        raise ValueError(f"Vive packet metadata differs on {path.name} {options}")
    return rows


def pipeline(stock, hybrid, cli, probe, work):
    frames = movie_frames(WIDTH, HEIGHT)
    rgb = b"".join(frames)
    samples = len(frames) * RATE // FPS
    pcm = b"".join(((i * multiplier + 73) & 65535).to_bytes(2, "little")
                   for i in range(samples) for multiplier in (181, 337))
    video, audio = work / "source.rgb", work / "source.s16"
    video.write_bytes(rgb)
    audio.write_bytes(pcm)

    builds = {"stock": stock, "hybrid": hybrid}
    movies = {}
    for name, build in builds.items():
        movie = work / f"{name}.mov"
        run(build / "ffmpeg", *FF, "-f", "rawvideo", "-pix_fmt", "rgb24",
            "-s", f"{WIDTH}x{HEIGHT}", "-framerate", str(FPS), "-i", video,
            "-f", "s16le", "-ar", str(RATE), "-ac", "2", "-i", audio,
            "-map", "0:v", "-map", "1:a", "-c:v", "qtrle", "-g", "5",
            "-threads:v", "1", "-c:a", "pcm_s16le", "-fflags", "+bitexact",
            "-flags", "+bitexact", "-movflags", "+faststart", movie)
        movies[name] = movie
    compare_bytes("two-stream MOV writers", movies["stock"].read_bytes(), movies["hybrid"].read_bytes())
    movie_rows = compare_probes(stock, probe, movies["hybrid"])
    video_rows = compare_probes(stock, probe, movies["stock"], "-select_streams", "0")
    limited = compare_probes(stock, probe, movies["hybrid"], "-select_streams", "1", "-read_intervals", "%+#3")
    assert len(video_rows) == len(frames) and len(limited) == 3 and all(r["stream_index"] == 1 for r in limited)
    for movie in movies.values():
        for name, build in builds.items():
            pixels = run(build / "ffmpeg", *FF, "-i", movie, "-map", "0:v:0", "-fps_mode", "passthrough",
                         "-pix_fmt", "rgb24", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1")
            compare_bytes(f"{name} video from {movie.name}", pixels, rgb)
            sound = run(build / "ffmpeg", *FF, "-i", movie, "-map", "0:a:0", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1")
            compare_bytes(f"{name} audio from {movie.name}", sound, pcm)

    png_pattern = work / "panel-%02d.png"
    run(hybrid / "ffmpeg", *FF, "-i", movies["hybrid"], "-map", "0:v:0", "-fps_mode", "passthrough",
        "-pix_fmt", "rgb24", "-pred", "paeth", "-c:v", "png", "-threads:v", "1", png_pattern)
    images = sorted(work.glob("panel-*.png"))
    assert len(images) == len(frames)
    for image, frame in zip(images, frames):
        rgba = b"".join(frame[i:i+3] + b"\xff" for i in range(0, len(frame), 3))
        decoded = run(cli, "-f", "image2pipe", "-c:v", "png", "-i", "-", "-pix_fmt", "rgba", "-f", "rawvideo", "-",
                      data=image.read_bytes())
        compare_bytes(image.name, decoded, rgba)

    audio_files = {}
    for fmt, options in (("s16le", ["-ar", str(RATE), "-ac", "2"]), ("wav", [])):
        flac = work / f"audio-{fmt}.flac"
        with subprocess.Popen([hybrid / "ffmpeg", *FF, "-i", movies["hybrid"], "-map", "0:a:0",
                               "-c:a", "pcm_s16le", "-f", fmt, "pipe:1"], stdout=subprocess.PIPE) as reader:
            try:
                subprocess.run([cli, "-f", fmt, *options, "-i", "-", "-f", "flac", flac],
                               stdin=reader.stdout, check=True)
            finally:
                reader.stdout.close()
            if reader.wait():
                raise ValueError(f"MOV-to-{fmt} pipe failed")
        audio_files[fmt] = flac
    flac = audio_files["wav"]
    compare_bytes("FLAC from raw and unknown-length WAVE pipes", flac.read_bytes(), audio_files["s16le"].read_bytes())
    for name, build in builds.items():
        sound = run(build / "ffmpeg", *FF, "-i", flac, "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1")
        compare_bytes(f"{name} FLAC", sound, pcm)
    flac_rows = compare_probes(stock, probe, flac)
    assert sum(int(r["duration"]) for r in flac_rows) == samples
    return {"input": {"width": WIDTH, "height": HEIGHT, "frames": len(frames), "fps": FPS, "sample_rate": RATE,
                      "channels": 2, "samples_per_channel": samples, "rgb_bytes": len(rgb), "pcm_bytes": len(pcm)},
            "movie_bytes": movies["stock"].stat().st_size, "movie_packets": movie_rows, "limited_audio": limited,
            "png_input_bytes": sum(p.stat().st_size for p in images), "standalone_rgba_bytes": len(frames) * WIDTH * HEIGHT * 4,
            "flac_bytes": flac.stat().st_size, "flac_packets": flac_rows,
            "identical_flac_pipe_inputs": list(audio_files)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock-build", "hybrid-build", "cli", "probe", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--media-revision", required=True, help="Vive source of the integrated upstream binaries")
    parser.add_argument("--program-revision", required=True, help="Vive source of the standalone commands and test")
    args = parser.parse_args()
    stock, hybrid = args.stock_build.resolve(), args.hybrid_build.resolve()
    for build in (stock, hybrid):
        verify_reference(build / "ffmpeg")
    with TemporaryDirectory(prefix="vive-media-commands-") as temp:
        result = pipeline(stock, hybrid, args.cli.resolve(), args.probe.resolve(), Path(temp))
    report = {"ffmpeg_revision": REVISION, "media_revision": args.media_revision,
              "program_revision": args.program_revision, **result}
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Two-stream MOV passed: {len(result['movie_packets'])} packets, "
          f"{result['input']['frames']} PNG frames, {len(result['flac_packets'])} FLAC packets.")


if __name__ == "__main__":
    main()
