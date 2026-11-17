"""Compare registered SBR DSP callbacks and real AAC decodes in RISC-V FFmpeg products."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from io import BytesIO
from itertools import product
from pathlib import Path
import shlex
import struct
import subprocess
import tempfile

WIDTHS = (128, 256, 512, 1024)
F32, B = 1 << 4, 1 << 11
MASKS = ("0", str(B), str(F32), str(F32 | B), "auto")
SLOTS = {"bands": 0, "squares": 1, "unit-squares": 1, "last-live-lane": 1, "covariance": 2, "prediction": 3, "gain": 4,
         "prediction-empty-flags": 3, "prediction-rounding": 3, "gain-rounding": 4, "noise-rounding": 5}
FATE = ("aac-al_sbr_hq_cm_48_2", "aac-al_sbr_hq_cm_48_5.1", "aac-al_sbr_hq_sr_48_2_fsaac48",
        "aac-al_sbr_ps_04_ur", "aac-al_sbr_ps_06_ur", "aac-fixed-al_sbr_hq_cm_48_2",
        "aac-fixed-al_sbr_hq_cm_48_5.1", "aac-fixed-al_sbr_hq_sr_48_2_fsaac48")


def emulator(args, width, half=None):
    cpu = f"rv{args.xlen},v=true,vlen={width},vext_spec=v1.0"
    if half is not None:
        cpu += f",rvv_vl_half_avl={str(half).lower()}"
    return [args.qemu, "-cpu", cpu, "-L", args.sysroot]


def records(cmd):
    stream = BytesIO(subprocess.check_output(cmd))
    fields = {}
    while header := stream.readline():
        name, case, size = header.split()
        key = name.decode(), int(case)
        raw = stream.read(int(size))
        if len(raw) != int(size) or key in fields:
            raise ValueError(f"invalid probe output at {key}")
        fields[key] = raw
    return fields


def compare(reference, checked, label, ieee):
    if reference.keys() != checked.keys():
        raise ValueError(f"{label}: different callback sequence")
    selection, = [k for k in reference if k[0] == "selection"]
    slots = reference[selection]
    if slots != checked[selection]:
        raise ValueError(f"{label}: registered selectors differ: {slots.hex()} vs {checked[selection].hex()}")
    compared = 0
    for (name, case), wanted in reference.items():
        if name == "selection":
            continue
        index = 5 + case % 4 if name in ("noise", "noise-flags") else SLOTS[name]
        if ieee and not slots[index]:
            continue
        actual = checked[name, case]
        if name in ("unit-squares", "last-live-lane"):
            expected = case if name == "unit-squares" else 1
            observed, = struct.unpack("<f", actual)
            if observed != expected:
                raise ValueError(f"{label}: {name} {case}, expected {expected}; got {observed}")
        if wanted != actual:
            offset = next((i for i, (x, y) in enumerate(zip(wanted, actual)) if x != y), min(len(wanted), len(actual)))
            backend = "vector" if slots[index] else "scalar"
            if name in ("noise-flags", "prediction-empty-flags"):
                mode, operand = divmod(offset, 7 if name == "noise-flags" else 9)
                raise ValueError(f"{label}: {backend} {name} case {case}, frm={mode}, input {operand}: "
                                 f"fflags {wanted[offset]:#x} vs {actual[offset]:#x}")
            word = offset // 4
            raise ValueError(f"{label}: {backend} {name} case {case}, IEEE={int(ieee)}, word {word}: "
                             f"{wanted[4*word:4*word+4].hex()} vs {actual[4*word:4*word+4].hex()}")
        compared += 1
    return selection[1], slots, compared


def callbacks(args):
    def run(profile):
        width, half, mask = profile
        cmd = emulator(args, width, half)
        def pair(ieee):
            return [records([*cmd, exe, mask, str(int(ieee))]) for exe in (args.stock_probe, args.checked_probe)]
        reference, checked = pair(False)
        flags, selected, finite = compare(reference, checked, profile, False)
        original_changes = 0
        if args.pristine_probe:
            original = records([*cmd, args.pristine_probe, mask, "0"])
            if original.keys() != reference.keys():
                raise ValueError(f"{profile}: pristine callback sequence differs")
            for (name, n), original_value in original.items():
                if original_value != reference[name, n]:
                    if name not in ("squares", "unit-squares", "last-live-lane") or not selected[1]:
                        raise ValueError(f"{profile}: native correction changed unexpected {name} {n}")
                    original_changes += 1
        edges = compare(*pair(True), profile, True)[2] if any(selected) else 0
        return width, half, mask, flags, selected, finite, edges, original_changes

    with ThreadPoolExecutor() as pool:
        policies = (False, True) if args.avl == "both" else (None,)
        rows = list(pool.map(run, product(WIDTHS, policies, MASKS)))
    for width, half, mask, flags, selected, finite, edges, _ in rows:
        if not half:
            print(f"VLEN {width}, {mask} (0x{flags:x}): selectors {selected.hex()}, "
                  f"{finite} finite outputs, {edges} selected IEEE outputs", flush=True)
    if args.pristine_probe:
        print(f"Pristine FFmpeg differs on {sum(r[7] for r in rows)} sum-of-squares outputs", flush=True)
    if not any(any(row[4]) for row in rows):
        raise ValueError("no accelerated callbacks were exercised")
    print(f"{len(rows)} vector-length/AVL/CPU profiles, {sum(r[5] for r in rows)} finite "
          f"and {sum(r[6] for r in rows)} selected IEEE outputs match", flush=True)


def pcm(args):
    names = ("al_sbr_cm_48_2.mp4", "al_sbr_sr_48_2_fsaac48.mp4", "al_sbr_ps_04_new.mp4")
    def run(case):
        width, mask, name = case
        flags = [] if mask == "auto" else ["-cpuflags", mask]
        cli = ["-v", "error", "-nostdin", "-xerror", *flags, "-threads", "1", "-i", args.samples / "aac" / name,
               "-map", "0:a:0", "-c:a", "pcm_f32le", "-f", "f32le", "pipe:1"]
        results = [subprocess.check_output([*emulator(args, width), ffmpeg, *cli])
                   for ffmpeg in (args.stock_ffmpeg, args.checked_ffmpeg)]
        wanted, observed = results
        if not wanted or wanted != observed:
            offset = next((i for i, (a, b) in enumerate(zip(wanted, observed)) if a != b),
                          min(len(wanted), len(observed)))
            raise ValueError(f"{case}: PCM first differs at sample {offset//4} (sizes {len(wanted)}, {len(observed)})")
        return len(observed)//4

    cases = list(product(WIDTHS, ("0", str(F32), str(F32 | B), "auto"), names))
    with ThreadPoolExecutor() as pool:
        total = sum(pool.map(run, cases))
    print(f"{len(cases)} whole streams, {total} decoded float32 samples match", flush=True)


def fate(args, receipts, label, ffmpeg, build, width=128):
    # Extract the commands from the product's own FATE makefile. Keep its
    # oneoff comparator, numerical tolerance and reference paths intact.
    # Executing in a private output directory also keeps both builds read-only.
    exec_string = shlex.join(map(str, emulator(args, width)))
    out = receipts / label
    (out / "tests/data/fate").mkdir(parents=True, exist_ok=True)
    for name in ("tiny_psnr", "base64"):
        tool = next(path for path in (build / "tests" / name, args.reference_build / "tests" / name) if path.exists())
        dst = out / "tests" / name
        if not dst.exists():
            dst.symlink_to(tool)
    targets = ["fate-" + name for name in FATE]
    output = subprocess.check_output(["make", "-sn", "V=1", "SAMPLES=" + str(args.samples), "TARGET_EXEC=" + exec_string,
                                      "TARGET_PATH=" + str(ffmpeg.parent), *targets], cwd=build, text=True)
    commands = {}
    for line in output.splitlines():
        if "tests/fate-run.sh " not in line:
            continue
        cmd = shlex.split(line)
        if cmd[1] in targets:
            cmd[0] = str((build / cmd[0]).resolve())
            commands[cmd[1]] = cmd
    if set(commands) != set(targets):
        raise ValueError(f"{label}: missing official recipes {set(targets)-set(commands)}")
    def run(name):
        cmd = commands["fate-" + name]
        ref = Path(cmd[7])
        if cmd[6] != "oneoff" or not ref.is_file() or ref.stat().st_size == 0:
            raise ValueError(f"{name}: missing official AAC reference/comparator: {cmd[6:8]}")
        proc = subprocess.run(cmd, cwd=out, capture_output=True, text=True)
        report = out / "tests/data/fate" / (name + ".rep")
        if report.read_text().split(":")[:2] != [name, str(proc.returncode)]:
            raise ValueError(f"{name}: FATE process and receipt disagree at {report}")
        detail = next((ln.strip() for ln in (proc.stdout + proc.stderr).splitlines()
                       if "MAXDIFF:" in ln), "")
        return name, proc.returncode, f"{label} VLEN {width} {name}: {ref.name}, FATE exit {proc.returncode} {detail}".rstrip()
    with ThreadPoolExecutor() as pool:
        rows = list(pool.map(run, FATE))
    for _, _, message in rows:
        print(message, flush=True)
    return [name for name, status, _ in rows if status]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("qemu", "sysroot", "stock_probe", "checked_probe", "stock_ffmpeg", "checked_ffmpeg", "samples"):
        p.add_argument(name, type=lambda x: Path(x).resolve())
    p.add_argument("--pristine-probe", type=lambda x: Path(x).resolve(),
                   help="Compare 8.1.1 before the RVV short-tail sum-of-squares correction.")
    p.add_argument("--pristine-ffmpeg", type=lambda x: Path(x).resolve(),
                   help="Record pre-correction FATE outcomes separately.")
    p.add_argument("--reference-build", type=lambda x: Path(x).resolve(),
                   help="Configured build supplying FATE recipes if the native reference CLI was relinked separately.")
    p.add_argument("--checked-build", type=lambda x: Path(x).resolve(),
                   help="Configured checked build supplying FATE recipes for a separately linked CLI.")
    p.add_argument("--xlen", choices=(32, 64), type=int, default=64, help="ISA word width of the FFmpeg products.")
    p.add_argument("--avl", choices=("default", "both"),
                   help="Use QEMU's default strip policy, or test both policies when rvv_vl_half_avl is available. "
                        "Defaults to both for RV64 and the emulator default for RV32.")
    p.add_argument("--fate-vlen", type=int, choices=WIDTHS, nargs="+", default=(128,),
                   help="Vector lengths for the official reference decodes (defaults to 128).")
    p.add_argument("--stage", choices=("all", "callbacks", "pcm", "fate"), default="all")
    p.add_argument("--receipts", type=Path, help="Keep the upstream FATE reports and failure logs here.")
    a = p.parse_args()
    a.reference_build = a.reference_build or a.stock_ffmpeg.parent
    a.checked_build = a.checked_build or a.checked_ffmpeg.parent
    a.avl = a.avl or ("both" if a.xlen == 64 else "default")
    if a.stage in ("all", "callbacks"):
        callbacks(a)
    if a.stage in ("all", "pcm"):
        pcm(a)
    if a.stage in ("all", "fate"):
        with tempfile.TemporaryDirectory() as tmp:
            receipts = a.receipts.resolve() if a.receipts else Path(tmp)
            failures = []
            for width in a.fate_vlen:
                out = receipts / f"vlen{width}" if len(a.fate_vlen) > 1 else receipts
                if a.pristine_ffmpeg:
                    fate(a, out, "pristine", a.pristine_ffmpeg, a.reference_build, width)
                for arm, ffmpeg, build in (("native", a.stock_ffmpeg, a.reference_build),
                                           ("checked", a.checked_ffmpeg, a.checked_build)):
                    failures.extend((arm, width, name) for name in fate(a, out, arm, ffmpeg, build, width))
            if failures:
                raise SystemExit(f"FATE failures: {failures}")
