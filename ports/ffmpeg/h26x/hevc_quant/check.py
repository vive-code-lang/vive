"""Exercise residual quantization at signed boundaries and in upstream HEVC conformance."""
import argparse
import ctypes as ct
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from h26x.hevc_quant.build import ROOTS, library

CASES = ("DELTAQP_A_BRCM_4", "DELTAQP_B_SONY_3", "DELTAQP_C_SONY_3", "INITQP_A_Sony_1",
         "INITQP_B_Sony_1", "TSKIP_A_MS_3", "SLIST_A_Sony_4", "SLIST_B_Sony_8",
         "SLIST_C_Sony_3", "SLIST_D_Sony_9", "QMATRIX_A_RExt_Sony_1",
         "Main_422_10_A_RExt_Sony_1", "PERSIST_RPARAM_A_RExt_Sony_3", "IPCM_B_RExt_NEC")
WORD, PTR = ct.c_uint64, ct.c_void_p


def arithmetic(core, native, cc):
    with tempfile.TemporaryDirectory() as work:
        out = Path(work)
        library(out, native, cc, core / "runtime")
        shared = out / "quant.so"
        subprocess.run([cc, "-shared", "-fPIC", "-I", core / "runtime",
                        *(out / (name + ".c") for name in ROOTS), "-o", shared], check=True)
        lib = ct.CDLL(str(shared))
        plan, scatter = lib.vive_hevc_quant_plan, lib.vive_hevc_quant_scatter
        plan.argtypes = [WORD] * 13 + [ct.POINTER(WORD)] * 3
        plan.restype = scatter.restype = ct.c_bool
        scatter.argtypes = [PTR, ct.c_size_t] * 5 + [WORD] * 5
        weights = bytes((i * 13 + 7) % 256 for i in range(1536))
        dc = bytes(range(190, 202))
        cb_qp = (29, 30, 31, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37)
        levels = (0, -1, 1, -32769, 32768, -9000000, 9000000)
        plans = groups = 0
        for depth in (8, 9, 10, 12):
            bias = 6 * (depth - 8)
            for component, chroma in ((0, 1), (1, 1), (2, 2), (2, 3)):
                for q in (-bias, 0, 29, 30, 43, 44, 50, 51):
                    for size in range(2, 6):
                        for enabled, skip, intra, bypass in ((0, 0, 0, 0), (1, 1, 0, 0),
                                                            (1, 0, 1, 0), (1, 0, 0, 1)):
                            pps, slc, cu = -3, 6, -2
                            scale, shift, slot = WORD(), WORD(), WORD()
                            assert plan(depth, size, chroma, component, q, bias, pps, slc, cu,
                                        enabled, skip, intra, bypass, ct.byref(scale),
                                        ct.byref(shift), ct.byref(slot))
                            effective = q
                            if component:
                                effective = max(-bias, min(57, q + pps + slc + cu))
                                if chroma == 1 and effective >= 30:
                                    effective = cb_qp[effective - 30] if effective <= 43 else effective - 6
                                elif chroma != 1:
                                    effective = min(51, effective)
                            effective += bias
                            # FFmpeg 8.1.1 zero-initializes both lookup tables' tail.
                            gain = (40 if effective in (74, 75) else
                                    (40, 45, 51, 57, 64, 72)[effective % 6] << (effective // 6))
                            matrix = (size - 2) * 6 + 3 * (not intra) + component
                            selected = matrix if enabled and not (skip and size > 2) else 24
                            expected = (0, 0, 24) if bypass else (gain, depth + size - 5, selected)
                            assert (scale.value, shift.value, slot.value) == expected
                            plans += 1
                            if q != 30 and not (depth == 12 and q in (50, 51)):
                                continue
                            side = 1 << size
                            positions = (0, 1, 3, side, side + 2, side * 2 + 1, side * side - 1)
                            for order in ("little", "big"):
                                raw = b"".join(n.to_bytes(8, order, signed=True) for n in levels)
                                indices = b"".join(p.to_bytes(2, order) for p in positions)
                                initial = b"\x55" * (side * side * 2)
                                output = ct.create_string_buffer(initial, len(initial))
                                assert scatter(raw, len(raw), indices, len(indices), weights, len(weights),
                                               dc, len(dc), output, len(initial), size, *expected, order == "big")
                                result = bytearray(initial)
                                for pos, value in zip(positions, levels):
                                    if not bypass:
                                        factor = 16
                                        if selected < 24:
                                            row, col = divmod(pos, side)
                                            small = min(side, 8)
                                            factor = weights[64 * selected + (row * small // side) * small +
                                                             col * small // side]
                                            if not pos and size >= 4:
                                                factor = dc[selected - 12]
                                        s = expected[1]
                                        value = max(-32768, min(32767, (value * gain * factor + (1 << (s - 1))) >> s))
                                    result[2 * pos:2 * pos + 2] = (value & 65535).to_bytes(2, order)
                                assert output.raw == result, (depth, size, component, expected, order)
                                groups += 1
        print(f"{plans} quantizer plans and {groups} sparse coefficient groups matched")


def fate(stock, checked, samples):
    targets = ["fate-hevc-conformance-" + name for name in CASES]
    for mode, build in (("stock", stock), ("Surface", checked)):
        subprocess.run(["make", *targets, "SAMPLES=" + str(samples.resolve())], cwd=build, check=True)
        for target in targets:
            name = target.removeprefix("fate-")
            receipt = (build / "tests/data/fate" / (name + ".rep")).read_text().split(":")
            assert receipt[:2] == [name, "0"], receipt
        print(f"{mode}: {len(targets)} upstream HEVC references matched")
    symbols = subprocess.check_output(["nm", "-u", checked / "libavcodec/hevc/cabac.o"], text=True)
    assert all("vive_" + n in symbols for n in ROOTS)
    # These streams exercise the two zero-initialized QP entries. The 8.1.1
    # configure-time FATE list predates their reference targets.
    for qp in (74, 75):
        source = samples / "hevc" / f"12bit-444-qp{qp}.hevc"
        flags = ["-v", "error", "-threads", "1", "-f", "hevc", "-i", source,
                 "-pix_fmt", "yuv444p12le", "-f", "framecrc", "-"]
        old, new = (subprocess.check_output([build / "ffmpeg", *flags]) for build in (stock, checked))
        assert any(line.startswith(b"0,") for line in old.splitlines()) and old == new, source.name
    print("held-out 12-bit QP 74 and 75 pictures matched stock")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True)
    parser.add_argument("--samples", type=Path, required=True)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    core = PORT.parents[1] / "core"
    arithmetic(core, core / ".lake/build/bin/nativeC", args.cc)
    fate(args.stock.resolve(), args.checked.resolve(), args.samples)
