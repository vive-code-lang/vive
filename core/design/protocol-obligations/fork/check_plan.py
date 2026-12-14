"""Check four-way fork admission and replay its generated Core workers on x86-64 Linux."""
import argparse
from itertools import product
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PAIRS = list(product(range(2), repeat=2))
WORKERS = list(product(("work", "settled"), repeat=2))
DESTINATIONS = ("neither", "only_right", "only_left", "both")


def target_table(workers):
    left, right = (worker == "work" for worker in workers)
    return [DESTINATIONS[2 * left * l + right * r] for l, r in PAIRS]


def run(core, out):
    source = HERE / "owners.vive"
    cli = ["lake", "env", "lean", "--run", HERE / "JoinPlan.lean"]

    def lean(*args):
        return subprocess.check_output([*cli, *args], cwd=core, text=True)

    requests, expected = [], []
    for workers in WORKERS:
        good = target_table(workers)
        for table in product((*DESTINATIONS, "escape"), repeat=4):
            requests.append(" ".join(("main", *workers, *table)))
            expected.append("ok" if list(table) == good else "refused")
    inputs = out / "requests.txt"
    inputs.write_text("\n".join(requests) + "\n")
    decisions = lean("batch", source, inputs).splitlines()
    (out / "admission.tsv").write_text("request\texpected\tactual\n" +
        "".join(f"{q}\t{e}\t{d}\n" for q, e, d in zip(requests, expected, decisions, strict=True)))
    assert decisions == expected
    print(f"Admission: {decisions.count('ok')} accepted and {decisions.count('refused')} refused.", flush=True)

    # This is a valid ordinary program with channel effects. The isolated
    # nonblocking adapter must decline it even before choosing continuations.
    channel = core / "examples/relay.vive"
    rejected = subprocess.run([*cli, channel, "main", "send", "receive", *("send",) * 4],
                              cwd=core, text=True, capture_output=True)
    assert rejected.returncode != 0 and not rejected.stdout and "only the heap" in rejected.stderr
    (out / "channel-refusal.log").write_text(rejected.stderr)

    # The cross-file worker has the same physical representation as work. The
    # private continuation is otherwise valid for precisely the left-only edge.
    scoped = out / "scoped.vive"
    support = out / "scope-lib.vive"
    support.write_text((HERE / "scope-lib.vive").read_text())
    # Same label and field positions, but only the parent's file owns this Token.
    parent = source.read_text().replace("main in la lf", "main in %Token.empty")
    scoped.write_text('import "scope-lib.vive" (branded)\nframe Token la:owner lf:word\n'
                      + parent.replace("pub proc work(", "proc work("))
    base = ["main", "work", "work", *target_table(("work", "work"))]
    assert "vive_checked_join" in lean(scoped, *base)
    for arg, replacement, diagnostic in ((1, "hidden", "private procedure"), (1, "branded", "frame mismatch"),
                                         (5, "hidden_left", "private procedure"), (5, "escape", "returns do not fit")):
        plan = base.copy()
        plan[arg] = replacement
        refused = subprocess.run([*cli, scoped, *plan], cwd=core, text=True, capture_output=True)
        assert refused.returncode != 0 and not refused.stdout and diagnostic in refused.stderr, refused
        (out / f"{replacement}-refusal.log").write_text(refused.stderr)

    size_rows = ["compiler\topt\tplan\tlowering\tentry_text_bytes\tentry_rodata_bytes\tunit_text_rodata_bytes"]
    profiles = {"gcc": ["gcc-13", "-O2"], "clang-lto": ["clang-18", "-O3", "-flto", "-fuse-ld=gold"],
                "gcc-san": ["gcc-13", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                            "-fno-omit-frame-pointer", "-no-pie"]}
    cases = [(w, target_table(w), False) for w in WORKERS]
    cases.append((("settled", "settled"), ["neither"] * 3 + ["neither_ok"], True))
    for workers, targets, status_only in cases:
        left, right = workers
        args = [source, "main", *workers, *targets]
        label = "both-succeeded" if status_only else f"{left}-{right}"
        case = out / label
        case.mkdir(exist_ok=True)
        unit = case / "unit.c"
        unit.write_text(lean(*args) + "\n")
        control = case / "full-table.c"
        control.write_text(lean("table", *args) + "\n")
        ref = json.loads(lean("reference", *args))
        (case / "reference.json").write_text(json.dumps(ref) + "\n")
        by_order = {(x["left"], x["right"], x["rightFirst"]): x["result"] for x in ref}
        assert len(by_order) == 8
        expected_rows = []
        for l, r in PAIRS:
            result = by_order[l, r, False]
            assert by_order[l, r, True] == result
            assert [row["receipts"] for row in result["rows"]] == [[0], [], [0], []]
            assert [row["next"] for row in result["rows"]] == [1, 0, 1, 0]
            held = 2 * (left == "work") * l + (right == "work") * r
            ok = l and r if status_only else held == 3
            assert result["status"] == ("ok" if ok else "err")
            assert result["rows"][1]["saved"] == [44 if status_only and ok else 40 + held]
            expected_rows.append(result)

        flags = [f"-DSTATUS_ONLY={int(status_only)}", "-std=c11", "-pthread", "-DVIVE_OBSERVE=1", "-I", core / "runtime",
                 f"-DLEFT_CAN_RETAIN={int(left == 'work')}", f"-DRIGHT_CAN_RETAIN={int(right == 'work')}"]
        common = [HERE / "driver.c", HERE / "status.c", core / "runtime/runtime.c"]
        for name, compiler in profiles.items():
            for fallback in (False, True):
                label = name + ("-eagain" if fallback else "")
                inject = ["-DFORCE_FALLBACK", "-Wl,--wrap=pthread_create"] if fallback else []
                exe = case / label
                subprocess.run([*compiler, *flags, *inject, unit, *common, "-o", exe], check=True)
                rows = subprocess.check_output([exe], text=True)
                (case / f"{label}.jsonl").write_text(rows)
                assert [json.loads(line) for line in rows.splitlines()] == expected_rows, label

        exe = case / "full-table"
        subprocess.run([*profiles["gcc"], *flags, control, *common, "-o", exe], check=True)
        rows = subprocess.check_output([exe], text=True)
        (case / "full-table.jsonl").write_text(rows)
        assert [json.loads(line) for line in rows.splitlines()] == expected_rows

        for cc, opt, source_unit in product(("clang-18", "gcc-13"), ("-O3", "-Os"), (unit, control)):
            name = f"{cc}{opt}-{source_unit.stem}"
            obj = case / f"{name}.o"
            subprocess.run([cc, opt, "-march=x86-64-v3", "-std=c11", "-ffunction-sections", "-fdata-sections",
                            "-I", core / "runtime", "-c", source_unit, "-o", obj], check=True)
            sections = subprocess.check_output(["size", "-A", "-d", obj], text=True)
            (case / f"{name}.sections").write_text(sections)
            sizes = {s[0]: int(s[1]) for line in sections.splitlines()
                     if len(s := line.split()) == 3 and s[0].startswith(".")}
            entry = sizes[".text.vive_checked_join"]
            table = sum(n for s, n in sizes.items() if s.startswith(".rodata.vive_checked_join"))
            whole = sum(n for s, n in sizes.items() if s.startswith((".text", ".rodata")))
            size_rows.append(f"{cc}\t{opt}\t{case.name}\t{source_unit.stem}\t{entry}\t{table}\t{whole}")

        if workers == ("work", "work"):
            swapped = unit.read_text().replace("case 1:", "case SWAP:").replace("case 2:", "case 1:").replace("case SWAP:", "case 2:")
            bad = case / "swapped.c"
            bad.write_text(swapped)
            exe = case / "swapped"
            subprocess.run([*profiles["gcc-san"], *flags, bad, *common, "-o", exe], check=True)
            failed = subprocess.run([exe], capture_output=True, cwd=case, text=True)
            (case / "swapped.log").write_text(failed.stderr)
            assert failed.returncode != 0 and "rows[0].v.owner.cells" in failed.stderr, failed.stderr
        print(f"{case.name}: 8 reference, 24 selected native and 4 full-table native runs matched.", flush=True)
    (out / "sizes.tsv").write_text("\n".join(size_rows) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--out", type=Path, help="retain generated sources, objects and raw observations")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        run(args.core.resolve(), args.out.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-checked-fork-") as tmp:
            run(args.core.resolve(), Path(tmp))
