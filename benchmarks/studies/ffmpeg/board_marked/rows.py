"""Run the checked decimal and Sobel clients with their original marked call sites."""
import subprocess

from benchmarks.toolchain_sources import issuer_lock
from benchmarks.studies.ffmpeg.sobel_frames.fixture import hd_inputs
from marks import observe, roles
from sources import ASSETS, DECIMAL, emit, inputs, issuer


def decimal(args, originals):
    historical = [("public-before", "prior-decimal", "decimal"), ("private-donor", "saturating", "decimal"),
             ("final-gcc", "strict", "decimal")]
    selected = roles(args.comparison, historical, [("before", "strict", "before"), ("after", "strict", "after")])
    rows = []
    for role, source, compiler in selected:
        core, tree = issuer(args, compiler), inputs(args, source, compiler)
        if args.stage_only:
            rows.append(dict(role=role, source=str(tree), core=str(core)))
            continue
        dest = args.products / "decimal" / role
        program = dest / "count-overflow"
        with issuer_lock(dest):
            if not program.is_file():
                dest.mkdir(exist_ok=True)
                unit = dest / "mkv_tag_microseconds.c"
                emit(core, tree / DECIMAL, "mkv_tag_microseconds", "vive_mkv_tag_microseconds", unit)
                subprocess.run([args.gcc, "-std=c11", "-O2", "-I", core / "runtime", unit,
                                ASSETS / "overflow_count.c", "-o", program], check=True)
        for length in (64, 4096):
            result = observe([program, length], args.artifacts / f"{role}-{length}.cg", check=args.check_only)
            rows.append(dict(role=role, digits=length, returned=True, microseconds=0,
                             historical_Ir=originals.get(role, {}).get(str(length)), **result))
    return rows


def sobel(args, originals):
    selected = roles(args.comparison, [("prior", "prior"), ("versioned", "multiview")],
                          [("before", "before"), ("after", "after")])
    height = 1080 if args.full else 66
    programs = {}
    for role, compiler in selected:
        core, tree = issuer(args, compiler), inputs(args, "sobel", compiler)
        if args.stage_only:
            programs[role] = dict(role=role, source=str(tree), core=str(core))
            continue
        dest = args.products / "sobel" / role
        program = dest / f"hd-{height}"
        with issuer_lock(dest):
            if not program.is_file():
                dest.mkdir(exist_ok=True)
                unit = dest / "sobel_icl_fma.c"
                obj = unit.with_suffix(".o")
                emit(core, tree / "rows.vive", "sobel_icl", "vive_sobel_icl_fma", unit)
                subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-fno-math-errno", "-mfma",
                                "-I", core / "runtime", "-include", tree / "vive_sobel.h", "-c", unit,
                                "-o", obj], check=True)
                client = ASSETS / "hd_row.c"
                if not args.full:
                    bounded = dest / "hd-prefix.c"
                    bounded.write_text(client.read_text().replace("height = 1080", f"height = {height}"))
                    client = bounded
                subprocess.run([args.cc, "-std=c11", "-O2", "-ffp-contract=off", "-I", tree, client,
                                obj, "-lm", "-o", program], check=True)
        programs[role] = program
    if args.stage_only:
        return list(programs.values())
    films = hd_inputs(args.products / "sobel" / "frames", args.stock)
    expected = {r["arm"]: r["instructions"] for r in originals}
    results = []
    for repeat in range(2 if args.full else 1):
        ordered = list(programs.items())
        if repeat:
            ordered.reverse()
        for role, program in ordered:
            result = observe([program, *films], args.artifacts / f"{role}-{repeat}.cg", check=args.check_only)
            old_role = {"prior": "stock", "versioned": "checked"}.get(role)
            results.append(dict(role=role, repeat=repeat, width=1920, interior_rows=height-2,
                                exact_pixels=(height-2)*1918, historical_Ir=expected.get(old_role) if args.full else None,
                                **result))
    return results
