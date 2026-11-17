"""Exercise the registered AAC codecs, parsers and ADTS/LOAS input and output formats together."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def ffmpeg(build, options, data=None):
    return subprocess.run([build / "ffmpeg", "-v", "error", "-nostdin", "-fflags", "+bitexact",
                           *options], input=data, capture_output=True, check=True).stdout


def pcm(build, fmt, wire):
    return ffmpeg(build, ["-f", fmt, "-i", "pipe:0", "-map", "0:a:0", "-c:a", "pcm_s16le",
                          "-f", "s16le", "pipe:1"], wire)


def packet_info(build, fmt, data):
    data = subprocess.run([build / "ffprobe", "-v", "error", "-f", fmt, "-i", "pipe:0", "-show_packets",
                           "-show_entries", "packet=pts,dts,duration,size,flags", "-of", "json"],
                          input=data, capture_output=True, check=True).stdout
    return json.loads(data)["packets"]


def transport(build, source, fmt, destination):
    # MP4 carries an AudioSpecificConfig. A seekable intermediate recovers
    # that configuration from ADTS when exercising a cross-container path.
    ffmpeg(build, ["-i", source, "-map", "0:a:0", "-c:a", "copy", "-bsf:a", "aac_adtstoasc",
                   "-f", "mp4", "-y", destination])
    wire = ffmpeg(build, ["-i", destination, "-map", "0:a:0", "-c:a", "copy", "-f", fmt, "pipe:1"])
    demux = "aac" if fmt == "adts" else "loas"
    packets = packet_info(build, demux, wire)
    replay = ffmpeg(build, ["-f", demux, "-i", "pipe:0", "-map", "0:a:0", "-c:a", "copy", "-f", fmt, "pipe:1"], wire)
    return wire, packets, pcm(build, demux, wire), replay


def check(stock, checked, samples):
    callers = {"libavformat/aacdec": "aacd_packet", "libavformat/loasdec": "loas_probe",
               "libavformat/adtsenc": "adts_mux_packet", "libavformat/rawdec": "raw_partial_packet",
               "libavcodec/aac_parser": "aacp_plan", "libavcodec/latm_parser": "loas_plan"}
    for build, enabled in ((stock, False), (checked, True)):
        for path, name in callers.items():
            roots = subprocess.check_output(["nm", "-u", build / (path + ".o")], text=True).split()
            if any(s.lstrip("_") == "vive_" + name for s in roots) != enabled:
                raise ValueError(f"unexpected {path} registration in {build}")
        roots = subprocess.check_output(["nm", "-u", build / "libavformat/latmenc.o"], text=True).split()
        if any(s.lstrip("_").startswith("vive_") for s in roots) != enabled:
            raise ValueError(f"unexpected LATM muxer registration in {build}")

    recordings = ["al04_44.mp4", "al22_chCfg0PCE_44.mp4", "al_sbr_cm_48_5.1.mp4",
                  "ct_faac-adts.aac", "CT_DecoderCheck/sbr_i-ps_i.aac"]
    with tempfile.TemporaryDirectory() as tmp:
        for name in recordings:
            source = samples / "aac" / name
            for fmt in ("adts", "latm"):
                a, b = [transport(build, source, fmt, Path(tmp) / (mode + ".mp4"))
                        for mode, build in (("orig", stock), ("new", checked))]
                if not a[0] or not a[1] or not a[2] or a != b:
                    raise ValueError(f"{name} differs on {fmt} bytes, packet timing, decoded audio or replay")
                if fmt == "latm" and b[0] != b[3]:
                    raise ValueError(f"{name} LOAS packets changed on stream-copy replay")
                print(f"{name} -> {fmt}: {len(b[1])} packets, {len(b[0])} wire bytes and {len(b[2])} PCM bytes match")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve())
