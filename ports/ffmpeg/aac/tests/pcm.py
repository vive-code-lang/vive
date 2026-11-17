"""Compare full-precision, fixed and signed-16 PCM from original AAC and LATM recordings."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

AAC = ("al04_44.mp4", "al06_44.mp4", "al15_44.mp4", "al17_44.mp4", "al22_chCfg0PCE_44.mp4",
       "am00_88.mp4", "ap05_48.mp4", "al_sbr_cm_48_5.1.mp4", "al_sbr_ps_04_new.mp4", "er_eld1001np_44_ep0.mp4")
LATM = ("latm_stereo_to_51.ts", "latm_000000001180bc60.mpg")


def compare(stock, checked, samples, item):
    name, decoder, format = item
    args = ["-nostdin", "-v", "error", "-c:a", decoder, "-i", samples / "aac" / name, "-map", "0:a:0",
            "-c:a", "pcm_" + format, "-f", format, "pipe:1"]
    runs = [subprocess.run([build / "ffmpeg", *args], capture_output=True, check=True) for build in (stock, checked)]
    diagnostics = [re.sub(rb"@ 0x[0-9a-fA-F]+", b"@ context", run.stderr) for run in runs]
    if diagnostics[0] != diagnostics[1]:
        raise ValueError(f"{name} ({decoder}, {format}) emitted different diagnostics")
    outputs = [run.stdout for run in runs]
    if not outputs[0] or outputs[0] != outputs[1]:
        raise ValueError(f"{name} ({decoder}, {format}) returned different PCM")
    return len(outputs[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    inputs = [(name, decoder) for name in AAC for decoder in ("aac", "aac_fixed")]
    inputs.extend((name, "aac_latm") for name in LATM)
    for profile in ("s16le", "native"):
        cases = [(name, decoder, ("s32le" if decoder == "aac_fixed" else "f32le") if profile == "native" else profile)
                 for name, decoder in inputs]
        with ThreadPoolExecutor() as pool:
            lengths = list(pool.map(lambda case: compare(args.stock, args.checked, args.samples, case), cases))
        print(f"{profile} PCM matched {len(cases)} full decodes and {sum(lengths)} bytes", flush=True)


if __name__ == "__main__":
    main()
