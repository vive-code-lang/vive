"""Compare three Rust spellings of the signed 16-bit to DAUD 24-bit encoder."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

REPO = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(REPO))
from benchmarks.catalog import Case
from benchmarks.measure import check, host, sample

ORIGINAL = "ceb32f8156668059f025ba78f717fc20b1fa0d6b"
PUBLIC_FIELDS = "02ebe3ec11481f0fff5d0a78f111d6185c5688ad"
RUST_SOURCE = "benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/baseline.rs"


def write(path, record):
    path.write_text(json.dumps(record, indent=2) + "\n")

def compile_control(source, output, commands):
    command = next(row for row in commands if any(value.endswith("baseline.rs") for value in row))
    actual = command.copy()
    input_index = next(i for i, value in enumerate(actual) if value.endswith("baseline.rs"))
    actual[input_index] = str(source)
    emit_index = actual.index("--emit") + 1
    actual[emit_index] = f"obj={output.with_suffix('.o')},link={output}"
    subprocess.run(actual, check=True)
    return actual

def qualify(binding):
    library = ctypes.CDLL(binding["library"])
    kernel = getattr(library, binding["symbol"])
    kernel.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    kernel.restype = ctypes.c_bool
    reverse = [int(f"{n:08b}"[::-1], 2) for n in range(256)]
    source = b"".join(i.to_bytes(2, "little") for i in range(65536))
    reference = b"".join((((reverse[i & 255] << 8) | reverse[i >> 8]) << 4).to_bytes(3, "big") for i in range(65536))
    data = ctypes.create_string_buffer(source)
    size = len(reference)
    buffer = (ctypes.c_uint8 * (size + 32))(*([0xA7] * (size + 32)))
    written = ctypes.c_uint64(0)
    ptr = ctypes.addressof(buffer) + 16
    assert kernel(data, len(source), ptr, size, 5, ctypes.byref(written))
    assert written.value == size and bytes(buffer) == b"\xa7" * 16 + reference + b"\xa7" * 16
    for length, capacity, mode in ((3, size, 5), (len(source), size - 1, 5), (2, size, 7)):
        written.value = 0xFEEDFACE
        assert not kernel(data, length, ptr, capacity, mode, ctypes.byref(written))
        assert written.value == 0xFEEDFACE and bytes(buffer) == b"\xa7" * 16 + reference + b"\xa7" * 16
    return {"input_words": 65536, "wire_bytes": size, "refusals": 3, "destination_guard_bytes": 32}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--built", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    p.add_argument("--repo", type=Path, default=REPO, help="Git checkout containing both public baseline revisions")
    p.add_argument("--cpu", type=int)
    p.add_argument("--measure", action="store_true")
    args = p.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    build = json.loads((args.built / "build.json").read_text())
    kernel = "audio_pcm_maps"
    original = build["products"][kernel]
    source = subprocess.check_output(["git", "-C", args.repo, "show", f"{ORIGINAL}:{RUST_SOURCE}"], text=True)
    command_file = Path(original["driver"]).parent / "commands.json"
    commands = json.loads(command_file.read_text())
    rust_command = next(row for row in commands if any(value.endswith("baseline.rs") for value in row))
    assert subprocess.check_output([rust_command[0], "-V"], text=True).strip() == build["toolchains"]["versions"]["rustc"]
    fields = subprocess.check_output(["git", "-C", args.repo, "show", f"{PUBLIC_FIELDS}:{RUST_SOURCE}"], text=True)
    start = source.index("        5=>for ")
    end = source.index("        _=>for ", start)
    pointers = source[:start] + """        5 => for i in 0..bytes / 2 {
            let raw = unsafe { src.as_ptr().add(2 * i).cast::<u16>().read_unaligned() };
            let word = u32::from(u16::from_le(raw).reverse_bits()) << 4;
            let field = unsafe { dst.as_mut_ptr().add(3 * i) };
            unsafe {
                field.write((word >> 16) as u8);
                field.add(1).write((word >> 8) as u8);
                field.add(2).write(word as u8);
            }
        },
""" + source[end:]
    variants = {"rust-slice": source, "rust-fields": fields, "rust-pointers": pointers}
    product = dict(original, arms={name: arm for name, arm in original["arms"].items() if name != "rust"})
    compilation = {}
    for role, body in variants.items():
        folder = out / role
        folder.mkdir(exist_ok=True)
        src = folder / "baseline.rs"
        src.write_text(body)
        lib = folder / Path(original["arms"]["rust"]["library"]).name
        compilation[role] = compile_control(src, lib, commands)
        product["arms"][role] = {"library": str(lib), "object": str(lib.with_suffix(".o")), "symbol": original["arms"]["rust"]["symbol"]}
    cases = [Case(**item) for item in build["cases"] if item["kernel"] == kernel]
    checks, failures = check(cases, {kernel:product}, 20261102, 1)
    assert not failures, failures
    full = {name:qualify(product["arms"][name]) for name in ("cpp", *variants)}
    counts = {}
    if sys.platform == "darwin":
        for role in ("cpp", *variants):
            binding = product["arms"][role]
            text = subprocess.check_output(["/usr/bin/otool","-tV",binding["library"]], text=True)
            (out / (role + ".asm")).write_text(text)
            lines = text.splitlines();start = lines.index("_" + binding["symbol"] + ":") + 1;body = []
            for line in lines[start:]:
                if line.endswith(":") and not line[:1].isspace():break
                body.append(line)
            counts[role] = {op:sum(op in l for l in body) for op in ("st3.", "ld3.", "rbit.")}
    output = {"source_revisions": {"rust-slice": ORIGINAL, "rust-fields": PUBLIC_FIELDS}, "host":host(args.cpu), "toolchains":build["toolchains"], "case_checks":checks, "full_domain":full, "instructions":counts, "commands":compilation, "runs":{}}
    if args.measure:
        case = next(case for case in cases if case.name == "pcm-daud-encode")
        for seed in (20261102,7112026):
            output["runs"][str(seed)] = sample(case, product, 12, 1.0, seed)
    write(out / "result.json", output)
    print("case checks",len(checks),"word checks",full,"instructions",counts)
    for seed, row in output["runs"].items():
        print(seed,{k:round(v["median"],3) for k,v in row["after_over"].items()},"vs cpp", {k:round(statistics.median(b["ns"][k]/b["ns"]["cpp"]for b in row["samples"]),3)for k in variants})
if __name__ == "__main__":
    main()
