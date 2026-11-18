"""Compare registered RISC-V PS callbacks across vector lengths and real FFmpeg decodes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from io import BytesIO
from itertools import product
from pathlib import Path
import subprocess


def records(data):
    fields = {}
    stream = BytesIO(data)
    while line := stream.readline():
        name, index, size = line.split()
        block = stream.read(int(size))
        if len(block) != int(size):
            raise ValueError("short callback output")
        fields[(name, int(index))] = block
    return fields


def compare(args):
    cpu_flags = (1 << 3, 1 << 4, 1 << 5, 1 << 11)
    masks = [str(sum(bit * yes for bit, yes in zip(cpu_flags, choices)))
             for choices in product((False, True), repeat=4)] + ["auto"]

    def emulator(width, half):
        rule = f"rv64,v=true,vlen={width},vext_spec=v1.0,rvv_vl_half_avl={'true' if half else 'false'}"
        return [args.qemu, "-cpu", rule, "-L", args.sysroot]

    def callbacks(case):
        width, half, mask = case
        exe = emulator(width, half)
        native, checked = [records(subprocess.check_output([*exe, binary, mask]))
                           for binary in (args.stock_probe, args.checked_probe)]
        if native.keys() != checked.keys():
            raise ValueError(f"callback sequence changed at {case}")
        for key, expected in native.items():
            if checked[key] != expected:
                at = next((i for i, (a, b) in enumerate(zip(expected, checked[key])) if a != b), -1)
                raise ValueError(f"VLEN={width}, half AVL={half}, flags={mask}, {key}, byte {at}")
        return native[b"selection", 0], len(native) - 1

    cases = list(product((128, 256, 512, 1024), (False, True), masks))
    with ThreadPoolExecutor() as pool:
        results = list(pool.map(callbacks, cases))
    if not any(any(selection) for selection, _ in results):
        raise ValueError("no vector callbacks were selected")
    print(f"{len(cases)} VLEN/AVL/CPU profiles, all eight callback selections and "
          f"{sum(n for _, n in results)} complete raw outputs agree", flush=True)

    if args.ieee_probes:
        for width, mask in product((128, 256, 512, 1024), ("0", "auto", str(sum(cpu_flags)))):
            tested = [subprocess.check_output([*emulator(width, False), binary, mask])
                      for binary in args.ieee_probes]
            if tested[0] != tested[1]:
                raise ValueError(f"IEEE raw sample bits differ at VLEN={width}, flags={mask}")
        print("12 profiles match signaling and quiet NaNs, infinities, signed zeros, "
              "subnormals and finite overflow inputs", flush=True)

    def audio(case):
        width, mask, name = case
        source = args.samples / "aac" / f"al_sbr_ps_{name}_new.mp4"
        opts = [] if mask == "auto" else ["-cpuflags", mask]
        cmd = ["-nostdin", "-v", "error", "-xerror", *opts, "-threads", "1", "-i", source,
               "-map", "0:a:0", "-c:a", "pcm_f32le", "-f", "f32le", "pipe:1"]
        original, observed = [subprocess.check_output([*emulator(width, False), exe, *cmd])
                              for exe in (args.stock_ffmpeg, args.checked_ffmpeg)]
        if not observed or observed != original:
            at = next((i for i, (a, b) in enumerate(zip(original, observed)) if a != b), -1)
            raise ValueError(f"VLEN={width}, flags={mask}, {source.name}: first byte {at}")
        return len(observed) // 4

    cases = list(product((128, 256, 512), ("0", str(sum(cpu_flags)), "auto"), ("04", "06")))
    with ThreadPoolExecutor() as pool:
        samples = sum(pool.map(audio, cases))
    print(f"{len(cases)} decoded stereo streams, all {samples} float32 PCM samples match", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("qemu", "sysroot", "stock_probe", "checked_probe", "stock_ffmpeg", "checked_ffmpeg", "samples"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--ieee-probes", type=Path, nargs=2, metavar=("STOCK", "CHECKED"),
                        help="probe.c binaries built with -DPS_IEEE_EDGES")
    compare(parser.parse_args())
