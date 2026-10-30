"""Link the measured native and stock bodies to the same isolated-operation timer."""
import argparse
import json
import os
from pathlib import Path

from check_words import HERE, CORE, run


SHAPES = [
    ("asc-65k", "ascending", 65536, 0, 1, 0),
    ("desc-65k", "ascending", 65536, 0, 1, 1),
    ("97-keys-65k", "ascending", 65536, 0, 1, 2),
    ("permuted-65k", "ascending", 65536, 0, 1, 3),
    ("near-65k", "ascending", 65536, 0, 1, 4),
    ("interior-permuted", "ascending", 65536, 32768, 1, 3),
    ("permuted-4k", "ascending", 4096, 0, 1, 3),
]
ORIENTATION = [
    ("near-65k-asc", "ascending", 65536, 0, 1, 4),
    ("near-65k-desc", "descending", 65536, 0, 1, 4),
    ("near-4k-asc", "ascending", 4096, 0, 1, 4),
    ("near-4k-desc", "descending", 4096, 0, 1, 4),
    ("permuted-65k", "ascending", 65536, 0, 1, 3),
    ("97-keys-65k", "ascending", 65536, 0, 1, 2),
    ("presorted-65k", "ascending", 65536, 0, 1, 0),
]


def prepare(profile, issuer, out, mixed=False):
    out.mkdir()
    record = json.loads((profile/"qualification.json").read_text())
    cc = os.environ["CC"]
    flags = ["-O3", "-march=x86-64-v3", "-std=c11"]
    driver, pad = out/"driver.o", out/"padding.o"
    run([cc, *flags, "-c", HERE/"clock_host.c", "-o", driver])
    assembly = out/"pad.S"
    assembly.write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
    run([cc, "-c", assembly, "-o", pad])
    cases = ORIENTATION if mixed else SHAPES
    layouts = ["clock-first", "clock-padded"]
    subjects, bindings, controls, golds = {}, {}, {}, {}
    for direction in sorted({c[1] for c in cases}):
        entry = "words_"+direction
        body = out/(entry+".o")
        run([cc, *flags, "-I", issuer/"runtime", "-c", profile/(entry+".c"), "-o", body])
        for role, obj in [("vive", body), ("rust", profile/(entry+".a"))]:
            addresses = set()
            for layout in layouts:
                key = role+"/"+layout+("/"+direction if mixed else "")
                exe = out/key
                exe.parent.mkdir(parents=True, exist_ok=True)
                parts = [driver, obj] if layout == "clock-first" else [pad, driver, obj]
                cmd = [cc, *flags, *parts, "-lm", "-ldl", "-pthread", "-o", exe]
                run(cmd)
                symbol = next(line for line in run(["nm", "-n", exe]).splitlines() if line.endswith(" T vive_sort_case"))
                addresses.add(symbol)
                subjects[key] = str(exe)
                bindings[key] = dict(link=list(map(str, cmd)), entry=symbol)
                for i, (label, selected, *args) in enumerate(cases):
                    if selected != direction:
                        continue
                    digest, ns = map(int, run([exe, *map(str, args), "1"]).split())
                    assert ns > 0 and golds.setdefault(str(i), digest) == digest
                    controls[key+"/"+label] = [digest, ns]
            assert len(addresses) == 2
    config = dict(candidate="vive", baselines=["rust"], layouts=layouts,
                  labels=[row[0] for row in cases], case_sizes=[row[2] for row in cases],
                  case_args=[row[2:] for row in cases], seed=676932, min_pilot_service_ns=30_000_000,
                  stage="scoped-sort-clock", samples="scoped-sort-samples",
                  region="Only sorting the selected initialized child. Construction and drain are outside the timer.")
    if mixed:
        config["case_subject_suffixes"] = ["/"+row[1] for row in cases]
    metadata = dict(subject_source=record["source"], preparation_source=run(["git","-C",CORE,"rev-parse","HEAD"]).strip(),
                    issuer=str(issuer), issuer_source=run(["git","-C",issuer,"rev-parse","HEAD"]).strip(),
                    rust=run([os.environ["RUSTC"],"--version"]).strip(), compiler=run([cc,"--version"]).splitlines()[0])
    for name, value in [("clock-config", config), ("subjects", subjects), ("bindings", bindings),
                        ("digests", golds), ("controls", controls), ("profile", metadata)]:
        (out/(name+".json")).write_text(json.dumps(value, indent=2)+"\n")
    print(len(controls), "source-bound controls", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--profile", type=Path, required=True)
    p.add_argument("--issuer", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--both-directions", action="store_true")
    args = p.parse_args()
    prepare(args.profile, args.issuer, args.out, args.both_directions)
