import os
from pathlib import Path
import subprocess
from build import HERE, core, load, stage


def replay(args):
    historical = load("owner-observations.json.gz")
    original = load("original-observations.json.gz")["ownership"]["typed-partition-owners"]
    folder = args.cache / "owners"
    folder.mkdir(parents=True, exist_ok=True)
    sdk = core(args, "historical")
    port = stage(folder / "project", "owners")
    source = port / "owners.vive"
    with (folder / "unit.c").open("wb") as output:
        subprocess.run([sdk / ".lake/build/bin/nativeC", "export", source, "sort_residents", "vive_owned_sort",
                        "--trust-foreign-module", source], stdout=output, check=True)
    programs = {}
    for role, flags in (("release", ["-O3", "-march=x86-64-v3"]),
                        ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])):
        programs[role] = folder / role
        subprocess.run([args.cc, "-std=c11", *flags, "-I", folder, "-I", sdk / "runtime",
                        HERE / "owner_host.c", "-o", programs[role]], check=True)
    programs["rust"] = folder / "rust"
    subprocess.run([args.rustc, "--edition=2021", "-Copt-level=3", HERE / "owner_stock.rs", "-o", programs["rust"]], check=True)
    cases = historical["cases.tsv"].splitlines()
    indices = [i for i, line in enumerate(cases) if args.profile == "original" or int(line.split()[0]) in (0, 7, 17)]
    tape = "".join(cases[i] + "\n" for i in indices)
    outcomes = {}
    for role, program in programs.items():
        gold = historical["rust.tsv" if role == "rust" else "native.tsv"].splitlines()
        current = subprocess.check_output([program], input=tape, text=True).splitlines()
        if current != [gold[i] for i in indices]: raise RuntimeError(("Original resident words, allocations or refusal changed", role))
        outcomes[role] = len(current)
    refs = historical["reference.tsv"]
    reference = None
    if args.reference:
        if not (sdk / ".lake/build/lib/lean/Vive/Values/Run.olean").exists():
            subprocess.run([args.lake, "build", "Vive.Values.Run"], cwd=sdk, check=True)
        plain = folder / "reference.vive"
        lines = []
        for line in source.read_text().splitlines():
            if line.startswith("import "):
                line = "import " + os.path.relpath(source.parent / line.split()[1], folder)
            elif line.startswith("private foreign trusted nounwind proc phase "):
                line = "private proc phase in point:word ok = err =\n  return ok\nend"
            lines.append(line)
        plain.write_text("\n".join(lines) + "\n")
        ref_tape = folder / "reference.tsv"
        ref_tape.write_text(refs)
        reference = subprocess.check_output([args.lake, "env", "lean", "--run", HERE / "Reference.lean", plain, ref_tape],
                                            cwd=sdk, text=True).strip()
        if reference != original["reference"]: raise RuntimeError(reference)
    return {"study": "owners", "profile": args.profile, "original": original, "complete_outputs": outcomes,
            "original_resident_observations": sum(int(cases[i].split()[0]) for i in indices),
            "reference_input_count": len(refs.splitlines()), "fresh_reference": reference}
