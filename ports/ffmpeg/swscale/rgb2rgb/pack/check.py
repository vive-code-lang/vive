"""Compare the complete public YUYV/UYVY packing footprints to FFmpeg."""
import argparse
import json
from pathlib import Path
import platform
import signal
import subprocess
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from registered.check import probe, run
from frame_checks import matching_frames


def cases():
    for source in ("yuv420p", "yuva420p", "yuv422p"):
        for dest in ("yuyv422", "uyvy422"):
            for w, h in ((16, 8), (17, 5), (32, 4), (33, 6), (48, 9)):
                # MMXEXT uses non-temporal 8-byte stores. Exercise its actual
                # overstore into padding as well as the next row when tight.
                align = (-4 * ((w + 1) // 2)) % 8
                for pad in (align, align + 16):
                    signs = [(0, 0), (7, 1), (1, 0)]
                    for si, di in signs:
                        slices = [(0, 0)]
                        if h > 2:
                            slices.append((2, 0))
                            if source == "yuv422p" or not h % 2:
                                slices.append((2, 1))
                        for split, bottom in slices:
                            yield source, dest, w, h, si, di, pad, split, bottom, w, h, 16
    for source, dest, flag in (("yuv420p", "yuyv422", 1), ("yuv420p", "uyvy422", 4),
                                ("yuv422p", "uyvy422", 4), ("yuv444p", "yuyv422", 16),
                                ("yuv420p", "uyvy422", 16 | (1 << 19))):
        yield source, dest, 16, 8, 0, 0, 32, 0, 0, 16, 8, flag


def alias_cases():
    for api in range(4):
        for vertical in (1, 2):
            for uyvy in (0, 1):
                for layout in range(10):
                    for width, tight, signs in ((16, 0, 0), (33, 0, 8), (49, 1, 7), (64, 0, 15)):
                        yield api, vertical, uyvy, width, 6, layout, signs, 0, tight
                    if vertical == 2:
                        yield api, vertical, uyvy, 32, 5, layout, 7, 0, 0
                    if api == 1:
                        for split in (-1, 1):
                            yield api, vertical, uyvy, 32, 6, layout, 0, split, 0
                    if api >= 2:
                        for width, tight, signs in ((1, 0, 0), (2, 0, 0), (18, 1, 0), (30, 1, 5), (35, 1, 10), (63, 0, 7)):
                            yield api, vertical, uyvy, width, 6, layout, signs, 0, tight


def alias_controls(case):
    api, vertical, _, width = case[:4]
    if api == 1 and vertical == 2 and width == 16:
        return (4, *case[1:]), case
    return case, case


def altivec_cases():
    # Vary every alignment of the original slice, including rows whose
    # pitches change their alignment and input overlapping the next store.
    for api in (2, 3):
        for uyvy in (0, 1):
            for width in (16, 32, 48, 64, 80):
                for overlap in range(3):
                    for phase in range(16):
                        layout = 10 + overlap * 16 + phase
                        signs = (5 * phase) & 15
                        yield api, 2, uyvy, width, 6, layout, signs, 0, 0
                        if api == 2 and width == 16:
                            for split in (-1, 1):
                                yield 1, 2, uyvy, 16, 6, layout, signs, split, 0


def footprint(stock, vive):
    faults = []
    for cpu in ("0", "1"):
        subprocess.run([vive, cpu, "raw-origin"], check=True)
        private = ["private-" + name for name in ("guard-src", "guard-dst", "guard-long-pitch", "guard-alias")]
        for mode in ("guard-src", "guard-dst", "guard-long-pitch", "guard-v", "guard-alias", *private):
            original = subprocess.run([stock, cpu, mode], cwd=stock.parent)
            if original.returncode in (-signal.SIGBUS, -signal.SIGSEGV):
                faults.append([cpu, mode, -original.returncode])
            else:
                original.check_returncode()
            subprocess.run([vive, cpu, mode], cwd=vive.parent, check=True)
        def read(exe, mode):
            return subprocess.check_output([exe, cpu, mode])
        for prefix in ("", "private-"):
            reference = read(stock, prefix + "fold-reference")
            if read(vive, prefix + "fold-guard") != reference:
                raise ValueError(f"bounded in-place group differs with CPU policy {cpu}, {prefix}pack")
        original = read(stock, "raw-padding")
        checked = read(vive, "raw-padding")
        # Interior padding belongs to the span bracketed by rows. The raw last
        # row contains one complete pair and has no reported padding extent.
        before_tail = 2 * 64 + 4
        if len(checked) != 192 or checked != original[:before_tail] + bytes([0xcb]) * (192 - before_tail):
            raise ValueError(f"raw final-row correction differs with CPU policy {cpu}")
        for mode in ("frame-padding", "graph-padding", "frame-reversed-v", "graph-reversed-v"):
            if read(stock, mode) != read(vive, mode):
                raise ValueError(f"{mode} output differs with CPU policy {cpu}")
    if platform.machine().startswith(("ppc", "powerpc")):
        original = subprocess.run([stock, "1", "altivec-edge"], stdout=subprocess.DEVNULL)
        if original.returncode in (-signal.SIGBUS, -signal.SIGSEGV):
            faults.append(["1", "altivec-edge", -original.returncode])
        else:
            original.check_returncode()
        expected = subprocess.check_output([stock, "1", "altivec-reference"])
        if subprocess.check_output([vive, "1", "altivec-edge"]) != expected:
            raise ValueError("bounded AltiVec group differs from aligned stock pixels and guards")
    return faults


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        stock, vive = (Path(directory) / arm for arm in ("stock", "vive"))
        probe(args.stock.resolve(), stock, args.cc, None)
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve())
        ppc = platform.machine().startswith(("ppc", "powerpc"))
        result = run(stock, vive, cases, backed=ppc)
        if ppc:
            # Independently delivered raw slices have no enclosing input
            # AVFrame. Check their bounded lookbehind with the tail oracle.
            result["raw_unsliced"] = run(stock, vive, lambda: (spec for spec in cases() if not spec[7]))["frames"]
        fixture = Path(__file__).resolve().with_name("footprint.c")
        probe(args.stock.resolve(), stock, args.cc, None, fixture)
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve(), fixture)
        result["stock_guard_page_signals"] = footprint(stock, vive)
        fixture = Path(__file__).resolve().with_name("alias_probe.c")
        probe(args.stock.resolve(), stock, args.cc, None, fixture)
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve(), fixture)
        result["alias_frames"] = sum(1 for _ in matching_frames(stock, vive, alias_cases, inputs=alias_controls))
        if ppc:
            result["altivec_frames"] = sum(1 for _ in matching_frames(stock, vive, altivec_cases, inputs=alias_controls))
        print(json.dumps(result))
