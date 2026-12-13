"""Exercise the whole files in docs/agent-guide.md or measure their context cost."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "docs/agent-guide.md"
VIVE = ROOT / "vive"
U = 2**64 - 1

# None means refusal. Calculate answers from the example's contract.
CASES = [
    ("meter", "settle", [9, 6], [3, 0]),
    ("meter", "settle", [4, 6], [4, 2]),
    ("sizes", "pages", [U, 2], 2**63),
    ("sizes", "pages", [0, 0], None),
    ("sizes", "fits", [U, 0, U], 1),
    ("sizes", "fits", [U, 1, U], 0),
    ("sizes", "next_index", [255], 256),
    ("sizes", "next_byte", [255], 0),
    ("sizes", "change", [0, 61], None),
    ("scale", "scaled", [U, U, U], U),
    ("scale", "scaled", [U, U, 1], None),
    ("float", "affine", ["1.5", 2, 1], 0x40800000),
    ("float", "from_wire", [0x3f800000], 0x40400000),
    ("float", "from_wire", [2**32], None),
    ("float", "fixed", [0xffffff, 2**64 - 150], 0x00800000),
    ("float", "fixed", [U, 2**64 - 127], 0x80000000),
    ("bounds", "endpoints", [U, 1], None),
    ("bounds", "span_length", [U, 1], 0),
    ("bounds", "following", ["hex:1234", 2, 0], 52),
    ("bounds", "following", ["hex:1234", 3, 0], None),
    ("bounds", "following", ["hex:1234", 1, 0], 256),
    ("bounds", "following", ["hex:1234", 2, U], None),
    ("control", "mode", ["hex:72"], 1),
    ("control", "mode", ["hex:7200"], None),
    ("control", "width", [2**32], 8),
    ("control", "priority", [1, 1], 3),
    ("control", "priority", [0, 0], 1),
    ("control", "ticks", [0], 1),
    ("control", "ticks", [1], 0),
    ("control", "ticks", [2], 9),
    ("control", "gcd", [18, 30], 6),
    ("control", "odds", [1, 5], 2),
    ("region", "measure", [6, 3], 27),
    ("region", "measure", [0, U], None),
    ("pair", "second", [7, 23], 23),
    ("actions", "update", [7, 3], 21),
    ("packet", "example", [], 154),
    ("packet", "checksum", ["hex:0000"], 0),
    ("packet", "checksum", ["hex:0002ff"], None),
    ("packet", "checksum", ["hex:000000"], None),
    ("halves", "lengths", ["hex:123456", 2], [2, 1]),
    ("halves", "lengths", ["hex:123456", 4], None),
    ("layout", "lane", ["hex:cafe0101020304", 0], 0x04030201),
    ("layout", "lane", ["hex:cafe010102030405", 0], None),
    ("bits", "fields", ["hex:af", 5], [5, 15]),
    ("bits", "fields", ["hex:af", 6], None),
    ("text", "ratio", ["hex:372f3132"], [7, 12]),
    ("text", "ratio", ["hex:372f30"], None),
    ("text", "decimal_roundtrip", [U], U),
    ("unicode", "status", ["hex:61c3"], [0, 1, 0]),
    ("unicode", "status", ["hex:61ff"], [0, 1, 1]),
    ("unicode", "width_of", ["hex:61c3a9", 1, 3], 2),
    ("unicode", "width_of", ["hex:61c3a9", 1, 2], None),
    ("codec", "check_quote", ["hex:02610a", "hex:22615c753030306122"], 9),
    ("codec", "check_quote", ["hex:02610a", "hex:22615c753030306222"], None),
    ("codec", "check_quote", ["hex:01ff", "hex:22ff22"], None),
    ("codec", "check_quote", ["hex:8000", "hex:2222"], None),
    ("rows", "shifted", [1], 39),
    ("rows", "shifted", [32767], None),
    ("blend", "sample", [], 319),
    ("windows", "first_mark", ["hex:00910003ff", 0, 3, 2], [2, 1]),
    ("windows", "first_mark", ["hex:00910003ff", 0, 2, 2], [2, 0]),
    ("windows", "first_mark", ["hex:000a", 1, 2, U], [0, 1]),
    ("windows", "first_mark", ["hex:0000", 1, 2, U], None),
    ("windows", "first_mark", ["hex:", U, 0, 1], [0, 0]),
    ("windows", "nonempty_blocks", ["hex:0001000002", 2], 2),
    ("windows", "locate", [5], [1, 1]),
    ("windows", "locate", [6], [3, 0]),
    ("events", "stable", [], 120),
    ("envelope", "inspect", [1, 18], 18),
    ("envelope", "inspect", [0, 18], None),
    ("mailbox", "exchange", [17, 25], 42),
    ("mailbox", "exchange", [U, 1], None),
    ("requests", "completed", [2, 2], 1),
    ("requests", "completed", [2, 3], 0),
    ("chain", "newest", [5], 4),
    ("slots", "probe", [0, 1], [1, 65]),
    ("slots", "probe", [0, 3], [1, 0]),
    ("slots", "probe", [1, 1], [0, 0]),
    ("distinct", "last", [], 4),
    ("names", "remember", ["hex:6100ff", 5], 5),
    ("prices", "best", [80], 80),
    ("prices", "best", [120], 100),
    ("replace", "lookup", [9], [1, 20, 11]),
    ("replace", "lookup", [4], [0, 0, 20]),
    ("timeline", "find", [8], 12),
    ("timeline", "find", [9], 32),
    ("timeline", "find", [2], None),
    ("routes", "compare", [7, 9, 2], [3, 2, 3]),
    ("routes", "compare", [23, 9, U - 1], [3, 2, 3]),
    ("routes", "compare", [0, 2, U], None),
    ("routes", "compare", [1, 0, U], [0, 0, 2]),
    ("routes", "compare", [0, 11, 0], [1, 2, 2]),
    ("weight", "total", [1, 4], 10),
    ("weight", "total", [0, 4], 6),
    ("widths", "bytes_between", [0, 255], 255),
    ("widths", "bytes_between", [8, 3], None),
    ("counter", "count", [2, 3], 10),
    ("operations", "cost", ["hex:77"], 5),
    ("operations", "allowed", [3], 7),
    ("palette", "rgb", [15], 0x2dff87),
    ("palette", "rgb", [16], None),
    ("lanes", "both", [40], [15, 40]),
    ("workers", "norm", [3, 4], 25),
    ("workers", "norm", [U, 0], None),
    ("wire", "read_or_zero", ["hex:1234", 0], 4660),
    ("wire", "read_or_zero", ["hex:1234", U], 0),
    ("validated", "length", ["hex:01026162"], 2),
    ("validated", "length", ["hex:0101"], None),
    ("charge", "available", [4, 3, 19], 7),
    ("charge", "budget", [4, 3, 9], None),
    ("charge", "budget", [U, 2, U], None),
    ("transfer", "inspect_one", [42], 42),
]


def extract(text, directory):
    # A filename on its own line names the next complete source block.
    pattern = r"^`([\w-]+(?:[./][\w-]+)*\.(?:vive|toml|h|c|cpp))`\n\n```\w+\n(.*?)^```$"
    for name, body in re.findall(pattern, text, flags=re.M | re.S):
        dest = directory / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("x", encoding="utf-8") as file:
            file.write(body)


def observe(file, entry, inputs, value, native, driver=(VIVE,)):
    args = ["opt", "probe", file, entry, "--"] if native else ["run", file, entry]
    args += list(map(str, inputs))
    output = subprocess.check_output([*driver, *args])
    result = json.loads(output)
    if native:
        if not result["match"]:
            raise ValueError(f"{args}: native mismatch {result}")
        result = result["reference"]
    expected = {"status": "err" if value is None else "ok", "result": value}
    if result != expected:
        raise ValueError(f"{args}: expected {expected}, received {result}")


def check(directory, native, installed=False):
    if installed:
        import vive

        driver = (sys.executable, "-I", "-m", "vive")
        runtime = vive.runtime
        version = subprocess.check_output([*driver, "--version"], text=True).strip()
        print(f"Using installed Vive {version}", flush=True)
    else:
        driver = (VIVE,)
        runtime = ROOT / "core/runtime"

    def run(*args, status=0):
        proc = subprocess.run(list(map(str, args)), cwd=directory, stdout=subprocess.PIPE)
        if proc.returncode != status:
            raise SystemExit(f"{args} exited {proc.returncode}, expected {status}\n{proc.stdout!r}")
        return proc.stdout

    def expect(case, actual, expected):
        if actual != expected:
            raise SystemExit(f"{case} returned {actual!r}, expected {expected!r}")

    for file in sorted(directory.glob("*.vive")):
        run(*driver, "check", file.name)
    for name, entry, inputs, value in CASES:
        observe(directory / (name + ".vive"), entry, inputs, value, native, driver)

    # A refused measure hides both coordinates. Inspect the edited region.
    client = directory / "region_client.vive"
    client.write_text("""import region.vive
fn retained(dx dy:word) -> x y:word
  r := region(1, 2, 4, 5)?
  if try translate(edit r, dx, dy) fail
  return r.x, r.y
""")
    observe(client, "retained", [7, U], [1, 2], native, driver)

    for index in (0, 1):
        refused = run(*driver, "run", "mailbox.vive", "exchange", 2, 3, "--deny-allocation", index)
        expect("mailbox allocation refusal", json.loads(refused), {"status": "err", "result": None})

    def value(name, entry, inputs, expected, *args, edits=None):
        values = [v if isinstance(v, str) else json.dumps(v) for v in inputs]
        output = run(*driver, "run", name + ".vive", "--entry", entry,
                     "--inputs", *values, *args, status=int(expected is None))
        result = {"status": "trap"} if expected is None else {"status": "ok", "value": expected}
        if edits is not None:
            result["mutableBytes"] = edits
        expect((name, inputs), json.loads(output), result)

    value("squares", "squares", [10], 385)
    value("squares", "squares", [11], None)
    value("fractions", "display", [20, 0], 0)
    value("fractions", "display", [20, 3], 7)
    value("choices", "distance", [9, 1], 0)
    value("choices", "distance", [1, 9], 8)
    value("wire", "pair", ["hex:1234", 0], {"tag": "Ok", "payload": [4660]})
    value("wire", "pair", ["hex:12", 0], {"tag": "Err", "payload": [1]})
    value("wire", "flip", ["hex:01fe"], 2, edits=[[254, 1]])
    value("ledger/use", "adjusted", [7], 14)
    permit = directory / "permit/client.vive"
    permit.with_name("replace.vive").write_text(permit.read_text().replace("using keep", "using replace"))
    for n, abort, keep, replace in [(0, True, 1, 1), (1, False, 0, 0), (2, False, 2, 2), (2, True, 3, 2)]:
        for file, result in [("client", keep), ("replace", replace)]:
            value("permit/" + file, "report", [n, abort], result, "--core-library", "permit/provider.vive")
    run(*driver, "emit-core-export", "wire.vive", "--entry", "pair", "-o", "pair_core.vive")
    run(*driver, "check", "pair_core.vive")

    run(*driver, "package", "pack", "data", "-o", "data.vpkg")
    (directory / "data").rename(directory / "unavailable")
    for index, value in [(0, [U, 1]), (1, [U, 0]), (2, None)]:
        output = run(*driver, "run", "cache", "--entry", "visit", "--inputs", index)
        expect(("cache.visit", index), json.loads(output),
               {"status": "err" if value is None else "ok", "result": value})

    run(*driver, "test", "demo")
    run(*driver, "run", "demo", "--bin", "scores", status=16)
    run(*driver, "test", "foreign")
    for mode, key in [((), "result"), (("surface",), "value")]:
        for divisor, value in [(0, 9), (1, 9), (4, 4)]:
            output = run(*driver, *mode, "run", "ratio", "--entry", "rate.bounded",
                         "--inputs", 17, divisor, 9)
            expect(("rate.bounded", divisor, key), json.loads(output), {"status": "ok", key: value})
    data = bytes(range(256)) * 9
    (directory / "sample").write_bytes(data)
    expect("show", run(*driver, "run", "show", "--", "sample"), data)
    run("show/.vive-build/show", "missing", status=1)
    run(*driver, "package", "build", "levels", "--kind", "static",
        "-o", "levels/liblevels.a", "--header", "levels/levels.h")
    callers = [(os.getenv("CC", "cc"), "c11", "check.c")]
    if native or installed:
        callers.append((os.getenv("CXX", "c++"), "c++20", "read.cpp"))
    for compiler, standard, source in callers:
        run(compiler, "-std=" + standard, "-I", runtime, "levels/" + source,
            "levels/liblevels.a", "-pthread", "-lm", "-o", "levels/check")
        run("levels/check")
    print("Vive agent guide examples passed.")


def count_tokens(text, baseline=None):
    import tiktoken

    enc = tiktoken.get_encoding("o200k_base")

    def costs(source):
        return {part.splitlines()[0]: len(enc.encode_ordinary(part))
                for part in re.split(r"(?=^## )", source, flags=re.M) if part}

    after = costs(text)
    total = len(enc.encode_ordinary(text))
    label = "Whole document (o200k_base)"
    if baseline is None:
        for heading, cost in after.items():
            print(f"{cost:6d}  {heading}")
        print(f"{total:6d}  {label}")
    else:
        before = costs(baseline)
        headings = dict.fromkeys([*after, *before, label])
        before[label] = len(enc.encode_ordinary(baseline))
        after[label] = total
        print("Before   After  Change  Section")
        for heading in headings:
            old, new = before.get(heading, 0), after.get(heading, 0)
            print(f"{old:6d}  {new:6d}  {new - old:+6d}  {heading}")
    if total > 25000:
        raise SystemExit(f"{total - 25000} tokens over budget")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--guide", type=Path, default=GUIDE, help="another revision of the guide")
    parser.add_argument("--installed", action="store_true", help="use this Python’s installed wheel and run the C++20 caller")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--native", action="store_true", help="also compare native C results and run the C++20 caller")
    mode.add_argument("--tokens", action="store_true", help="count tokens instead of running examples")
    mode.add_argument("--compare-tokens", type=Path, metavar="BASE", help="show how section sizes changed from BASE")
    mode.add_argument("--extract", type=Path, metavar="DIR", help="write the examples to a new directory")
    args = parser.parse_args()
    text = args.guide.read_text(encoding="utf-8")
    if args.tokens:
        count_tokens(text)
    elif args.compare_tokens:
        count_tokens(text, args.compare_tokens.read_text(encoding="utf-8"))
    elif args.extract:
        args.extract.mkdir()
        extract(text, args.extract)
    else:
        with tempfile.TemporaryDirectory(prefix="vive-guide-") as tmp:
            directory = Path(tmp)
            extract(text, directory)
            check(directory, args.native, args.installed)


if __name__ == "__main__":
    main()
