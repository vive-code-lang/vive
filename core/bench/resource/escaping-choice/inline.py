"""Check a proposed inline choice against its buffer-based Core control."""
import argparse
import csv
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def run(args, **kwargs):
    return subprocess.run(args, text=True, check=True, stdout=subprocess.PIPE, **kwargs).stdout


def compare(profile, product, out, baseline):
    inputs = "".join(" ".join(row[key] for key in ("a", "b", "x", "y", "deny")) + "\n"
                     for row in baseline)
    normal = {(row["a"], row["b"], row["x"], row["y"]): row
              for row in baseline if row["deny"] == "-1"}
    output = run([product], input=inputs)
    results = []
    for row, raw in zip(baseline, output.splitlines(), strict=True):
        first = tuple(row[key] for key in ("a", "b", "x", "y"))
        expected = normal[first]
        ok, word, attempts, frees, bytes0, bytes1, acquired, closed, order = raw.split()
        assert (ok, word, acquired, closed, order) == tuple(
            expected[key] for key in ("ok", "result", "acquired", "closed", "close_order")), (row, raw)
        assert (attempts, frees, bytes0, bytes1) == ("0",) * 4, (row, raw)
        results.append([*first, row["deny"], *raw.split()])
    with (out / f"inline-{profile}.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(baseline[0].keys())
        writer.writerows(results)
    return {"calls": len(results), "closed": sum(int(row[-2]) for row in results),
            "layout": list(map(int, run([product, "layout"]).split()))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="output of the ordinary Core check.py")
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--sanitizer-cc", default="clang-18")
    a = parser.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    for name, left, right, header in [
        ("FileOrPair", "HeldFile", "SocketPair", "file-or-pair.h"),
        ("WordOrChoice", "uint64_t", "FileOrPair", "word-or-choice.h"),
    ]:
        proof = run([a.lean, "--run", HERE / "Inline.lean", name, left, right, out / header])
        (out / (name + "-proof.txt")).write_text(proof)
    flags = ["-std=c11", "-O2", "-I", out, "-DOBSERVE_ALLOC", "-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc"]
    result = {}
    for profile, cc, extra in [("vive", a.cc, []), ("asan", a.sanitizer_cc,
                               ["-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])]:
        sources = [HERE / "inline-client.c", HERE / "provider.c"]
        product = out / f"inline-{profile}"
        run([cc, *flags, *extra, "-DCONTROL", HERE / "host.c", *sources, "-o", product])
        with (a.baseline / f"{profile}.tsv").open() as f:
            result[profile] = compare(profile, product, out, list(csv.DictReader(f, delimiter="\t")))
        nested = out / f"nested-{profile}"
        run([cc, *flags, *extra, HERE / "inline-nested.c", *sources, "-o", nested])
        counts = list(map(int, run([nested]).split()))
        assert counts[:2] == [20, 15], counts
        result[profile]["nested"] = dict(zip(("calls", "closed", "layout_bytes"), counts, strict=True))
    sizes = {}
    for mode in ["O3", "Oz"]:
        obj = out / f"inline-{mode}.o"
        run([a.cc, "-std=c11", "-" + mode, "-I", out, "-c", HERE / "inline-client.c", "-o", obj])
        sizes[mode] = int(run(["size", obj]).splitlines()[1].split()[0])
    result["object_text_bytes"] = sizes
    (out / "inline-result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()

