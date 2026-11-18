"""Compare the registered IEC 61937 muxer and demuxer on FFmpeg's media samples."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avcodec_client import compile_unit_probe

MEDIA = (
    "ac3/monsters_inc_5.1_448_small.ac3", "eac3/the_great_wall_7.1.eac3",
    "mp3-conformance/compl.bit", "aac/ct_faac-adts.aac",
    "dts/dts_es.dts", "dts/master_audio_7.1_24bit.dts", "dts/dtsx_7.1.4_24bit.dts", "dts/dts.ts",
    "truehd/atmos.thd", "truehd/spdifenc-branch-padding.thd", "truehd/ticket-1726-monocut.thd",
)


def check_dts(products, work):
    outputs = []
    for build in products:
        exe = work / build.name
        compile_unit_probe(build, "libavformat/spdifenc.c", HERE / "dts_probe.c", exe)
        outputs.append(subprocess.check_output([exe]))
    if outputs[0] != outputs[1]:
        raise ValueError("DTS burst histories differ")
    subprocess.run([exe, "truncated"], stdout=subprocess.DEVNULL, check=True)
    counts = outputs[0].rsplit(b"\nsummary ", 1)[1].split()
    print("%d DTS header histories, %d diagnostics and %d complete HD payloads matched" % tuple(map(int, counts)))


def compare(products, command, args, label):
    outcomes = []
    for build in products:
        p = subprocess.run([build / command, "-loglevel", "error", *args], capture_output=True)
        outcomes.append((p.returncode, p.stdout))
        if p.returncode < 0:
            raise ValueError(f"{build.name}/{label}: signal {-p.returncode}")
    if outcomes[0] != outcomes[1]:
        (left, a), (right, b) = outcomes
        offset = next((i for i, (x,y) in enumerate(zip(a,b)) if x != y), min(len(a),len(b)))
        raise ValueError(f"{label}: status {left}/{right}, {len(a)}/{len(b)} bytes, first difference at {offset}")
    return outcomes[0]


def cases(products, samples, work):
    out = work / "carrier.spdif"
    encoded = refused = probed = recovered = sent = received = 0
    for path in MEDIA:
        source = samples / path
        if not source.is_file():
            raise FileNotFoundError(source)
        for rate in ((0, 48000, 192000, 768000) if path.startswith("dts/") else (0,)):
            for flags in ([], ["-spdif_flags", "+be"]):
                label = (path, rate, flags)
                rc, payload = compare(products, "ffmpeg", ["-i", source, "-map", "0:a:0", "-c:a", "copy",
                            "-f", "spdif", "-dtshd_rate", str(rate), "-dtshd_fallback_time", "1", *flags, "-"], label)
                if rc:
                    refused += 1
                    continue
                if not payload:
                    raise ValueError(f"empty carrier for {label}")
                sent += len(payload)
                encoded += 1
                if flags:
                    continue
                out.write_bytes(payload)
                rc, _ = compare(products, "ffprobe", ["-show_packets", "-show_streams", out], ("probe",label))
                probed += rc == 0
                rc, data = compare(products, "ffmpeg", ["-f", "spdif", "-i", out, "-map", "0:a:0",
                                                      "-c:a", "copy", "-f", "data", "-"], ("demux",label))
                received += len(data)
                recovered += rc == 0 and bool(data)
    print(f"{encoded} mux outputs, {refused} refusals, {sent:,} carrier bytes, "
          f"{probed} successful probes, {recovered} extracted streams, {received:,} payload bytes matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive"):
        p.add_argument(arg, type=Path)
    p.add_argument("--samples", type=Path, required=True)
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as work:
        products = (args.stock.resolve(), args.vive.resolve())
        check_dts(products, Path(work))
        cases(products, args.samples, Path(work))
