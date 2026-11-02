"""Build the released lookup and entry clients and the original set layout treatments."""
import fcntl
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.byte_suffix.run import checkout
from benchmarks.studies.stdlib.stable_retain.prepare import stage_issuer

LOOKUP = "98758111a71b4372bd5e036a90ae4dd34e9e91c4"
ENTRY = "e7182ba38fc0e87a78663f14902502ea057967ac"
SET = "8d1aa9de2b8eec96ae1b92e5ccc8ba2e0656610a"
SHUFFLE = "5cf47463c87c69adddad34ef1af60054872be440"
READ_SET = "8ead9ccae9099220e59bb13036b0169d57227232"
PREVIOUS_READ = "f54b0c841b2eccd5e04e073c711bcb3adbccce16"
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"


def source(args, revision, name):
    return subprocess.check_output(["git", "-C", args.repo, "show", revision + ":" + name])


def compiler(args, revision):
    core = args.issuers / revision / "core"
    if (core / ".lake/build/bin/nativeC").is_file():
        return core.resolve()
    folder = args.issuers / revision
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        core = stage_issuer(args.repo, folder, revision, {})
        if not (core / ".lake/build/bin/nativeC").is_file():
            subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    return core


def build(args, variant, edition="original"):
    is_lookup = variant == "borrowed"
    is_entry = variant in ("entry", "composed")
    is_read = variant.startswith("read-")
    pin = LOOKUP if is_lookup else ENTRY if is_entry else READ_SET if is_read else SET
    revision = {"before": BEFORE, "after": AFTER}.get(edition, pin)
    dest = args.cache / "products" / variant / revision
    dest.parent.mkdir(parents=True, exist_ok=True)
    with (dest.parent / (revision + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (dest / "build.json").is_file():
            return dest
        sdk = compiler(args, revision)
        with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
            root = Path(tmp) / "source"
            benches = ["algorithms", "owned-vector", "ordered", "owned-collections"]
            if is_lookup:
                benches += ["borrowed-hash", "borrowed_lookup"]
            elif is_entry:
                benches += ["map-entry", "ordered-entry"]
            paths = ["core/std", "core/bench/lifecycles.py", *("core/bench/" + x for x in benches)]
            available = subprocess.check_output(["git", "-C", args.repo, "ls-tree", "--name-only", pin, *paths], text=True).splitlines()
            checkout(args.repo, pin, available, root)
            core = root / "core"
            (core / "runtime").symlink_to(sdk / "runtime", target_is_directory=True)
            (core / ".lake").symlink_to(sdk / ".lake", target_is_directory=True)
            set_file = core / "std/owned_hash_set.vive"
            if variant == "composed":
                entry = core / "bench/map-entry/entry.vive"
                entry.write_text(entry.read_text().replace("import cached.vive", "import composed.vive"))
            elif is_read:
                (core / "std/previous-set.vive").write_bytes(source(args, PREVIOUS_READ, "core/std/owned_hash_set.vive"))
            elif not is_lookup and not is_entry:
                if variant in ("stock", "shuffled-stock", "grouped-stock"):
                    set_file.write_bytes(source(args, "53a1395", "core/std/owned_hash_set.vive"))
                elif variant == "growth-double":
                    set_file.write_text(set_file.read_text().replace("mul next_cap cap 4", "add next_cap cap cap"))
                elif variant in ("grouped", "two-head"):
                    with gzip.open(HERE / "set-sources.json.gz", "rt") as stream:
                        set_file.write_text(json.load(stream)[variant])
                if variant.startswith("shuffled-"):
                    patch = source(args, SHUFFLE, "core/bench/owned-collections/set-diagnostics/shuffled-workload.patch")
                    subprocess.run(["patch", "--batch", "-p1"], cwd=root, input=patch, check=True)
            if edition == "after":
                for path in core.rglob("*.vive"):
                    path.write_text(path.read_text().replace("import storage\n", ""))
            output = Path(tmp) / "products"
            output.mkdir()
            env = os.environ | {"CC": args.cc, "CXX": args.cxx, "RUSTC": args.rustc}
            with (output / "build.log").open("w") as log:
                result = subprocess.run([sys.executable, "-I", "-S", "-B", HERE / "build_actor.py", core, sdk, output, variant], env=env, stdout=log, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError((output / "build.log").read_text()[-2500:])
            (output / "build.json").write_text(json.dumps({"variant": variant, "source": pin, "issuer": revision, "edition": edition}, indent=2) + "\n")
            output.rename(dest)
    return dest
