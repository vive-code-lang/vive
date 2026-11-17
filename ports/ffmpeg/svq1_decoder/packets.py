"""Exercise the registered SVQ1 decoder through packet admission, reference changes and allocation errors."""
import argparse
import filecmp
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.video_decoder_check import Tape, client, run


def picture(width, height, *, temporal=3, tag=0, extension="00"):
    # Explicit dimensions with unsplit, zero-filled intra vectors. Each aligned
    # 16x16 block consumes one split bit and the seven-bit skip code.
    header = f"{0x20:022b}{temporal:08b}{tag:02b}"
    if tag == 0:
        header += f"00000111{width:012b}{height:012b}"
    header += extension
    blocks = ((width + 15) // 16) * ((height + 15) // 16)
    blocks += 2 * ((width // 4 + 15) // 16) * ((height // 4 + 15) // 16)
    bits = header + ("00000001" if tag == 0 else "1") * blocks
    return int(bits.ljust((len(bits) + 7) // 8 * 8, "0"), 2).to_bytes((len(bits) + 7) // 8, "big")


def check(stock, candidate, samples):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        programs = [client(build, work / name) for name, build in (("stock", stock), ("surface", candidate))]
        test_count = 0
        for sample in ("marymary-shackles.mov", "ct_ending_cut.mov"):
            tape_file = work / "input.tape"
            subprocess.run([programs[0], "dump", samples / "svq1" / sample, tape_file], check=True, capture_output=True)
            tape = Tape.read(tape_file)
            original = tape.packets[:12]
            custom = [(1, picture(32, 48)), (0, picture(32, 48, tag=1)), (1, picture(48, 32))]
            bad = [bytes(8), bytes.fromhex("000140"), (0x20 << 2).to_bytes(3,"big") + bytes(1),
                   picture(0, 16), picture(48, 32, tag=3), picture(32, 48, extension="11111")]
            cases = [("ordinary", original, {}), ("flush", original, {"flush": 3}),
                     ("resize", custom, {}), ("missing-reference", custom[1:2], {}),
                     ("non-reference", original, {"discard": 8}), ("keyframes", original, {"discard": 32}),
                     ("skip-all", original, {"discard": 48}), ("refused-frame", original, {"fault": 2})]
            cases += [(f"damaged-{i}", [original[0], (0,payload), *original[1:4]], {}) for i,payload in enumerate(bad)]
            for label, packets, opts in cases:
                path = tape.write(work / "case.tape", packets)
                dest = [work / "original.frames", work / "surface.frames"]
                logs = [run(exe, path, out, 0, 0, len(packets), opts.get("flush",-1), opts.get("fault",0),
                            {"VIVE_VIDEO_DISCARD": str(opts.get("discard",0))}) for exe,out in zip(programs,dest)]
                if logs[0] != logs[1] or not filecmp.cmp(*dest, shallow=False):
                    raise ValueError(f"{sample} {label}\n{logs[0][-900:]!r}\n{logs[1][-900:]!r}")
                if label == "resize" and (b"shape=32,48" not in logs[0] or b"shape=48,32" not in logs[0]):
                    raise ValueError(f"resize fixture did not reach both dimensions: {logs[0][-900:]!r}")
                test_count += 1
        print(f"{test_count} public SVQ1 packet scenarios matched stock frames, statuses and held references")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("samples", type=Path)
    a = p.parse_args()
    check(a.stock.resolve(), a.candidate.resolve(), a.samples.resolve())
