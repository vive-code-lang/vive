"""Hold the linked query's start address modulo 64 fixed across the three real workers."""
from pathlib import Path
from types import SimpleNamespace

from benchmarks.studies.stdlib.slice_predicate.prepare import region, relink
from products import call

RESIDUES = (0, 16, 32, 48)


def diagnostic_cases(families, available):
    """The six positive two-seed frozen comparisons in the original layout grid."""
    return [case for case in available if families[case[0]]["kind"] == "word"
            and (families[case[0]]["pattern"], families[case[0]]["right"], case[3]) in
                (("unique", "clang", "kernel-first"), ("unique", "rust-pure", "kernel-first"),
                 ("repeated", "rust-pure", "clock-first"))]


def link_at_residues(args, clock, role, family, layout, destination):
    products = args.cache / "products" / role / family["kind"] / family["pattern"]
    worker = next(products.glob("*.a")) if role.startswith("rust-") else products / "worker.o"
    original, body = region(products / layout)
    directory = destination / role / family["kind"] / family["pattern"] / layout
    directory.mkdir(parents=True, exist_ok=True)
    linker = SimpleNamespace(cc=args.cxx if role == "clang" else args.cc)
    subjects = {}
    rows = []
    for padding_bytes in RESIDUES:
        source = directory / ("pad-" + str(padding_bytes) + ".s")
        source.write_text(f'.text\n.p2align 6\n.fill {padding_bytes},1,0x90\n.section .note.GNU-stack,"",@progbits\n')
        padding = source.with_suffix(".o")
        call(args.cc, "-c", source, "-o", padding)
        executable = directory / ("subject-" + str(padding_bytes))
        relink(linker, clock / "driver.o", clock / "bridge.o", worker, executable, layout, (padding,))
        address, emitted = region(executable)
        if body != emitted:
            raise ValueError(f"Relinking changed the timed worker for {role}, {family['pattern']}, {layout}")
        residue = address % 64
        subjects[residue] = executable
        rows.append(dict(role=role, kind=family["kind"], pattern=family["pattern"], layout=layout,
                         original_address=original, address=address, residue=residue,
                         padding_bytes=padding_bytes, unchanged_query_bytes=len(body)))
    if set(subjects) != set(RESIDUES):
        raise ValueError((role, family["pattern"], layout, sorted(subjects)))
    return subjects, rows


def matched(args, clock, families, cases, directory):
    prepared = {}
    observations = []
    subjects = {}
    expanded = []
    treatments = {}
    for tag, n, mode, layout in cases:
        family = families[tag]
        for side in ("left", "right"):
            role = family[side]
            key = role, family["kind"], family["pattern"], layout
            if key not in prepared:
                prepared[key], rows = link_at_residues(args, clock, role, family, layout, directory)
                observations.extend(rows)
            for residue, path in prepared[key].items():
                name = f"{tag}-mod{residue}"
                treatments[name] = {**family, "residue": residue}
                subjects[name, side, layout] = path
                if side == "left":
                    expanded.append((name, n, mode, layout))
    return treatments, expanded, subjects, observations
