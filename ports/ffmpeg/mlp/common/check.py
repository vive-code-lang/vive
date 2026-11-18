"""Compare MLP and TrueHD header decisions, bit cursors, and stream bytes."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def check(stock, checked, library, samples):
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "mlp-common-oracle"
        cmd = client_link(stock)
        i = cmd.index("ffprobe_g")
        cmd[i:i+1] = [str(exe), "-std=c11", "-I", str(stock), "-I", str((stock/"src").resolve()),
                      "-I", str(HERE), str(HERE/"oracle.c")]
        subprocess.run([*cmd, library], cwd=stock, check=True)
        subprocess.run([exe], check=True)

    def compare(args, source=None):
        blobs = []
        for build in (stock, checked):
            p = subprocess.run([build/"ffmpeg", "-v", "error", "-nostdin", *args],
                               input=source, capture_output=True)
            if p.returncode:
                raise RuntimeError((args, p.returncode, p.stderr))
            blobs.append(p.stdout)
        assert blobs[0] == blobs[1], args
        return blobs[0]

    pcm = b"".join(((i*259 + (i//2)**2) & 65535).to_bytes(2,"little") for i in range(4096*2))
    for codec in ("mlp", "truehd"):
        encoded = compare(["-f","s16le","-ar","48000","-ac","2","-i","pipe:0",
                           "-c:a",codec,"-strict","experimental","-flags","+bitexact","-f",codec,"pipe:1"], pcm)
        decoded = compare(["-f",codec,"-i","pipe:0","-f","s16le","pipe:1"], encoded)
        # MLP pads a final partial access unit to 40 samples at 48 kHz.
        padding = ((-4096 % 40) * 4) if codec == "mlp" else 0
        assert decoded == pcm + bytes(padding)
        print(f"{codec}: {len(encoded)} encoded bytes and {len(pcm)} PCM bytes")
    if samples:
        for path in [samples/"lossless-audio/luckynight-partial.mlp", samples/"lossless-audio/truehd_5.1.raw",
                     *sorted(p for p in (samples/"truehd").glob("*") if p.is_file())]:
            dialect = "mlp" if path.suffix == ".mlp" else "truehd"
            frames = compare(["-f",dialect,"-i",path,"-f","framecrc","pipe:1"])
            print(path.name, len(frames.splitlines()), "framecrc lines")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "library"):
        cli.add_argument("--" + name, type=Path, required=True)
    cli.add_argument("--samples", type=Path)
    a = cli.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.library.resolve(), a.samples)
