"""Run an independent Rust oracle against generated C and replay saved inputs in Core."""
import json
import os
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory


def rust_profiles(output, oracle, sources, includes, cc, rustc):
    sanitize = "-fsanitize=address,undefined"
    include_flags = [arg for path in includes for arg in ("-I", path)]
    profiles = {}
    for name, flags, link in (
        ("release", ["-O3"], []),
        ("fatal", ["-O2", sanitize, "-fno-sanitize-recover=all"],
         ["-C", "default-linker-libraries=yes", "-C", "link-arg=" + sanitize]),
    ):
        directory = output / name
        directory.mkdir()
        objects = []
        for source in sources:
            obj = directory / (source.stem + ".o")
            subprocess.run([cc, "-std=c11", *flags, *include_flags,
                            "-c", source, "-o", obj], check=True)
            objects.extend(("-C", "link-arg=" + str(obj)))
        exe = directory / "oracle"
        subprocess.run([rustc, "--edition=2021", "-O", "-C", "linker=" + cc,
                        *objects, *link, oracle, "-o", exe], check=True)
        raw = subprocess.check_output([exe], text=True)
        (directory / "stdout.txt").write_text(raw)
        fields = raw.split()
        profiles[name] = dict(zip(fields[::2], map(int, fields[1::2]), strict=True))
    if profiles["release"] != profiles["fatal"]:
        raise AssertionError(profiles)
    return profiles


def issue_workers(issuer, directory, source, entry, symbol, callees, *, env=None, run=subprocess.run):
    """Keep the C unit and the manifest that assigns its private symbols together."""
    manifest = directory / "interface.json"
    run([issuer / ".lake/build/bin/nativeC", "export-many", "--interface", manifest,
         source, directory, entry, symbol], check=True, env=env)
    workers = json.loads(manifest.read_text())["exports"][0]["workers"]
    names = {}
    for callee in callees:
        names[callee], = (w["symbol"] for w in workers if w["procedure"] == callee)
    return directory / f"{symbol}.c", names


def export_workers(issuer, source, entry, symbol, callees, env=None):
    with TemporaryDirectory() as tmp:
        unit, names = issue_workers(issuer, Path(tmp), source, entry, symbol, callees, env=env)
        return unit.read_text(), names


def worker_symbols(issuer, source, entry, callees, *, env=None):
    return export_workers(issuer, source, entry, "vive_probe", callees, env)[1]


def worker_symbol(issuer, source, entry, callee, *, env=None):
    return worker_symbols(issuer, source, entry, [callee], env=env)[callee]


def worker_declaration(unit, symbol):
    """Find a generated declaration including any conditional inline attributes."""
    prefix = r"^static inline\s+(?:(?:#|__attribute__)[^\n]*\n)*(bool|int) "
    decl, = re.finditer(prefix + symbol + r"\(([^\n]*)\);$", unit, re.M)
    return decl[0][:-1], decl[1], decl[2]


def outline_worker(unit, symbol, region):
    """Give one worker an out-of-line symbol for an instruction measurement."""
    declaration, result, args = worker_declaration(unit, symbol)
    assert unit.count(declaration) == 2, symbol
    body = unit.replace(declaration, f"__attribute__((noinline)) {result} {region}({args})")
    return body.replace(symbol + "(", region + "(")


def observed_export(issuer, source, entry, symbol, callee, observer, *, args="a0", resolver=None):
    """Return pristine C and a copy that observes the original arguments at callee entry."""
    if resolver is None:
        original, workers = export_workers(issuer, source, entry, symbol, [callee])
        worker = workers[callee]
    else:
        native = issuer / ".lake/build/bin/nativeC"
        original = subprocess.check_output([native, "export", source, entry, symbol], text=True)
        worker = run_lean(issuer, resolver, source, entry, callee)
    signature = rf"(\b{worker}\([^()\n]+\) \{{)"
    observed, count = re.subn(signature, rf"\1\n  {observer}({args});", original)
    assert count == 1, (entry, callee, worker)
    return original, observed


def run_lean(issuer, driver, *inputs):
    """Use the issuer's Lean modules and SDK when running an interpreted driver."""
    command = [os.environ.get("LAKE", "lake"), "-d", issuer, "env", "lean", "--run", driver, *inputs]
    env = {"VIVE_LIBRARY_ROOT": str(Path(issuer).resolve().parent), **os.environ}
    return subprocess.check_output(command, text=True, env=env).strip()


def check_history(issuer, source, out, samples, *, filename="reference.tsv"):
    """Save each oracle row with its original fields and run the corresponding host calls."""
    from core.tests.integration.reference_cases import check_calls

    calls = []
    with (out / filename).open("w") as tape:
        for row, call in samples:
            print(*row, file=tape)
            calls.append(call)
    return len(check_calls(source.resolve(), calls, issuer))


def string_sample(row, ok, attempts, frame):
    """Replay a string_history result with its 64-byte header and untouched suffix."""
    from core.tests.integration.reference_cases import Call

    prep, mode, cut, deny, src = row
    size = len(src) + 64
    args = ("hex:" + src.hex(), "hex:" + "a5" * size, prep, mode, cut)
    result = int.from_bytes(frame[:8], "little") if ok else None
    call = Call("string_history", args, result, after=frame.ljust(size, b"\xa5"),
                fuel=3_000_000, deny=-1 if deny == 2**64-1 else deny, attempts=attempts)
    return (*row[:4], ok, attempts, len(src), *src, *frame), call


def packed_words(words):
    return struct.pack(f"<{len(words)}Q", *words)


def word_view(words, slots):
    """Prepare an all-ones view and its expected little-endian contents, including untouched bytes."""
    size = 8 * slots
    return "hex:" + "ff" * size, packed_words(words).ljust(size, b"\xff")


def scalar_copy(entry, args, result, source, after):
    """Replay a byte-for-byte scalar copy without creating an owner."""
    from core.tests.integration.reference_cases import Call

    inputs = ("hex:" + source.hex(), "hex:" + "ff" * len(after), *args)
    call = Call(entry, inputs, result, after=after, fuel=100_000, owners=0)
    return (*args, result, *source, *after), call


def check_word_images(issuer, source, entry, out, samples, *, fuel):
    """Record the scalar arguments, result and complete byte image for each call."""
    from core.tests.integration.reference_cases import Call

    def records():
        for args, result, words in samples:
            dst, image = word_view(words, len(words))
            yield (*args, result, *image), Call(entry, (dst, *args), result, after=image, fuel=fuel)
    return check_history(issuer, source, out, records())
