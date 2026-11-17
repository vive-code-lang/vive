"""Compare Apple's registered AudioConverter decoders through FFmpeg 8.1.1."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import wave

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audiotoolbox.build import CODECS
from upstream.avclient import client_link


def fixtures(target, out, samples):
    wavefile = out / "source.wav"
    with wave.open(str(wavefile), "wb") as audio:
        audio.setparams((2, 2, 44100, 0, "NONE", ""))
        audio.writeframes(b"".join(struct.pack("<hh", (i * 73 & 32767) - 16384,
                                              ((i * i) & 65535) - 32768) for i in range(24576)))
    files = {}
    for codec, fmt in (("aac", "m4a"), ("ac3", "ac3"), ("adpcm_ima_qt", "mov"),
                       ("alac", "mov"), ("eac3", "eac3"), ("mp2", "mp2"),
                       ("pcm_alaw", "wav"), ("pcm_mulaw", "wav")):
        path = out / (codec + "." + fmt)
        subprocess.run([target / "ffmpeg", "-y", "-nostdin", "-v", "error", "-i", wavefile,
                        "-ac", "2", "-c:a", codec, "-f", "mov" if fmt == "m4a" else fmt, path], check=True)
        files[codec] = path
    # Three Layer I frames with valid headers and zero allocation in every subband.
    layer1 = out / "silence.mp1"
    layer1.write_bytes((bytes.fromhex("ffff40c0") + bytes(132)) * 3)
    files["mp1"] = layer1
    ilbc = out / "silence.lbc"
    ilbc.write_bytes(b"#!iLBC20\n" + bytes(38 * 5))
    files["ilbc"] = ilbc
    if samples:
        for codec, path in {"amr_nb": "amrnb/7.4k.amr", "gsm_ms": "gsm/ciao.wav",
                            "mp3": "mp3-conformance/sin1k0db.bit",
                            "qdm2": "qdm2/subpacket12.mov"}.items():
            files[codec] = samples / path
    return files


def qualify(build, out, samples, extra):
    out.mkdir(parents=True, exist_ok=True)
    files = fixtures(build / "stock", out, samples)
    files.update(extra)
    observations = {}
    differences = {}
    packets = {}
    for arm in ("stock", "vive"):
        exe = build / arm / "ffmpeg"
        registered = subprocess.check_output([exe, "-hide_banner", "-decoders"], text=True)
        if any(" " + c + "_at " not in registered for c in CODECS):
            raise ValueError(f"{arm} did not register all AudioToolbox decoder names")
        target = build / arm
        command = client_link(target)
        client = out / ("packets-" + arm)
        command[command.index("ffprobe_g")] = str(client)
        command[1:1] = ["-I", target, "-I", build / ("src-" + arm), HERE / "packets.c"]
        subprocess.run(command, cwd=target, check=True)
        result = {}
        for codec, path in files.items():
            probe = [exe, "-v", "error", "-nostdin", "-c:a", codec + "_at", "-i", path,
                     "-map", "0:a:0", "-c:a", "pcm_s16le", "-f", "s16le", "-"]
            process = subprocess.run(probe, capture_output=True)
            pcm = out / (arm + "-" + codec + ".pcm")
            pcm.write_bytes(process.stdout)
            (out / (arm + "-" + codec + ".log")).write_bytes(process.stderr)
            result[codec] = (process.returncode, len(process.stdout))
            if arm == "vive":
                if result[codec] != observations["stock"][codec]:
                    raise ValueError(f"AudioToolbox {codec} changed exit or sample count")
                stock = (out / ("stock-" + codec + ".pcm")).read_bytes()
                if codec == "aac":
                    # Capturing AudioConverter's returned S16 buffer isolated a
                    # one-LSB AAC difference upstream of the checked PCM copy.
                    delta = [abs(a[0] - b[0]) for a, b in zip(struct.iter_unpack("<h", stock),
                                                                struct.iter_unpack("<h", process.stdout))]
                    differences[codec] = {"samples": sum(d != 0 for d in delta),
                                          "maximum_lsb": max(delta, default=0)}
                    if differences[codec]["maximum_lsb"] > 1:
                        raise ValueError("AAC PCM exceeds the measured AudioConverter rounding difference")
                elif process.stdout != stock:
                    raise ValueError(f"AudioToolbox {codec} changed PCM")
        for codec in ("adpcm_ima_qt", "pcm_alaw", "pcm_mulaw"):
            for width, side in ((16, 0), (32, 0), (16, 1)):
                if side and codec != "adpcm_ima_qt":
                    continue
                key = f"{codec}-{width}-{side}"
                data = subprocess.check_output([client, codec + "_at", files[codec], str(width), str(side)])
                target = out / (arm + "-" + key + ".packets")
                target.write_bytes(data)
                if arm == "vive" and (not data or data != (out / ("stock-" + key + ".packets")).read_bytes()):
                    raise ValueError(f"AudioToolbox {key} packet observations changed")
                packets[key] = len(data)
        observations[arm] = result
    if not any(n and status == 0 for status, n in observations["vive"].values()):
        raise ValueError("AudioConverter produced no PCM")
    return {"registrations": CODECS, "decoding": observations, "pcm_differences": differences,
            "packet_transcripts": packets}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--samples", type=Path, help="FFmpeg FATE sample directory")
    p.add_argument("--input", action="append", default=[], metavar="CODEC=PATH")
    a = p.parse_args()
    extra = {codec: Path(path) for codec, path in (e.split("=", 1) for e in a.input)}
    report = qualify(a.build.resolve(), a.out.resolve(), a.samples, extra)
    (a.out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["decoding"]["vive"], indent=2))
