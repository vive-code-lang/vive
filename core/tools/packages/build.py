"""Incremental Core package admission, native compilation and linking."""
import argparse
from collections.abc import Callable
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile
import time

# Direct invocations, including isolated wheel launches, start outside the package.
if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = "tools.packages"

from .admission import admit, installed_wheel, source_request, wheel_identity
from .cache import CacheRace, Store, publish, stamp
from .compiler import package_compiler, write
from .contracts import declaration_name, public_contracts
from .manifest import SDK_ROOT, lock, manifest_path, public_worker, requested_member, resolve
from .regions import Regions

CORE = SDK_ROOT


@dataclass
class Session:
    store: Store
    work: Path
    compiler: Callable
    identity: str | list
    wheel: str | None
    stats: dict

    def query(self, action, value):
        dest = self.work / (action + ".json")
        self.compiler(action, write(self.work / (action + "-request"), value), dest)
        return json.loads(dest.read_bytes())

    def admit(self, packages, *, located):
        return admit(packages, self.compiler, self.identity, self.store, self.work, self.stats,
                     located=located, wheel=self.wheel)


def build(args, packages, store, work, compiler, compiler_id, wheel):
    root = packages[-1]
    stats = dict(checked=[], reused=[], admitted_packages=[], refreshed_packages=[], planned=[], optimized=[], objects=[], imported_bodies={},
                 linked=False, plan_rebuilt=False, plan_workers=0, packages=[p.identity for p in packages])
    session = Session(store, work, compiler, compiler_id, wheel, stats)
    if args.action == "inspect" and args.edits:
        if root.binary:
            raise ValueError("--edits needs a source package")
        # The reader admits the root and its overlay against the same dependency images.
        deps = session.admit(packages[:-1], located=True)
        request = source_request(root, deps.packages, deps, full=True)
        request["edits"] = str(args.edits.resolve())
        request["allowLocalRenaming"] = args.allow_local_renaming
        request["explain"] = args.explain
        return session.query("inspect-edits", request), None
    located = args.debug_info or args.action == "loops" or bool(args.emit_dir)
    project = session.admit(packages, located=located)
    images = project.images
    entry = args.entry
    if entry and args.action in ("run", "inspect", "calls"):
        header = images.header(root)
        if args.surface:
            # Select reachable bodies. The compiler diagnoses missing value declarations.
            entry = public_worker(root, header, entry) or entry
        else:
            entry = requested_member(root, header, entry)
    if args.action == "calls":
        return images.call_graph(packages, entry), None
    if args.action == "contract":
        return session.query("contract", images.contract_query(root, args.entry)), None
    stats["check_seconds"] = time.perf_counter() - args.started
    if args.action == "signature":
        header = images.header(root)
        frames, sites = signature_headers(root.identity, header, args.entry)
        logical = images.logical_interfaces(packages) if frames else header.get("logical", {})
        query = dict(identity=root.identity, logical=logical, entry=args.entry,
                     templates=header.get("templates", []), frames=frames, valueSites=sites)
        return session.query("signature", query), None
    if args.action == "interface":
        header = images.header(root)
        public = {m["signature"]["name"]: m for m in header["members"] if not m["signature"]["isPrivate"]}
        return {"package": root.identity, "contracts": public_contracts(project.index(root), map(project.index, packages)),
                **({"modules": header["logical"]} if header.get("logical") else {}),
                **({"data": dict(symbols)} if (symbols := root.data_symbols) else {}),
                "requires_default_fp": sorted(n for n, m in public.items() if m["abi"]["fp"]),
                "optimization": {n: m["effects"] for n, m in public.items()}}, None
    stats["evaluated"] = []
    data = Regions(project, session)
    if data.versions:
        stats["data_seconds"] = time.perf_counter() - args.started - stats["check_seconds"]
    if args.action == "check":
        return stats, None
    if args.action in ("run", "inspect"):
        if not args.entry:
            raise ValueError(f"package {args.action} requires --entry MODULE.MEMBER")
        needed = images.call_index(packages).reachable([entry])
        query = dict(packages=images.link_inputs(packages, needed), root=entry, inputs=args.inputs)
        if args.action == "run" and data.versions:
            refs = {r for p in packages for n, names in images.header(p).get("dataReads", {}).items()
                    if n in needed for r in names}
            query["byteFiles"] = data.files(sorted(refs))
        query["entryRanges"] = images.header(root).get("entryRanges", {}).get(entry, [])
        if args.surface:
            logical = images.logical_interfaces(packages)
            site = next((d["header"] for d in procedure_headers(root.identity, header)
                         if d["procedure"]["name"] == entry), None)
            query["valueCall"] = dict(identity=root.identity, entry=args.entry, logical=logical, site=site)
        return session.query(args.action, query), None
    return args.native.NativeBuild(session, args, project, data).run()


def procedure_headers(identity, header):
    return (d for file in header["headers"] if file["file"].startswith(identity + "/")
            for d in file["declarations"] if d["procedure"])


def signature_headers(identity, header, entry):
    """Select frames and value implementation sites by their public source names."""
    modules = [m for m in header.get("logical", {}).values() if m["package"] == identity]
    values = {f["symbol"]: m["module"] + "." + f["name"] for m in modules for f in m["functions"]
              if not entry or entry == m["module"] + "." + f["name"]}
    if modules:
        selected = {symbol for m in modules for name, symbol in m["core"].items()
                    if not entry or entry == m["module"] + "." + name}
    else:
        signatures = (m["signature"] for m in header["members"])
        selected = {s["name"] for s in signatures if not s["isPrivate"] and not s["isMethod"]
                    and (not entry or s["name"] == entry)}
    if not selected and not values:
        return [], []
    frames, sites = [], []
    for d in procedure_headers(identity, header):
        symbol = declaration_name(d["procedure"]["name"])
        if symbol in selected:
            frames.append(d)
        if symbol in values:
            # The value contract is in the logical API. Only send the worker's coordinates.
            sites.append((values[symbol], dict(d["header"], words=[])))
    return frames, sites


def build_target(args, root, name, entry):
    from . import toolchain

    destination = root.path.parent / ".vive-build"
    if entry:
        if not name or Path(name).name != name or name in (".", ".."):
            raise ValueError(f"invalid program name {name!r}")
        if args.action == "test":
            destination /= "tests"
        out = args.output or destination / name
        products = {"executable": out}
        kind = "executable"
    else:
        kind = args.kind or "shared"
        suffix = ".a" if kind == "static" else (".dylib" if toolchain.apple_target(args.target) else ".so")
        out = args.output or destination / ("lib" + root.name + suffix)
        products = {"library": out}
        if args.header:
            if args.header.resolve() == out.resolve():
                raise ValueError("the C header and library need distinct output paths")
            products["public-header"] = args.header
    flags = args.ldflag
    if kind == "shared" and toolchain.apple_target(args.target):
        flags = toolchain.dylib_flags(out, flags)
    if kind != "static" and args.debug_info and toolchain.apple_target(args.target):
        products.update(toolchain.dsym_files(out.with_name(out.name + ".dSYM"), out.name))
    return argparse.Namespace(**{**vars(args), "action": "build", "kind": kind, "program": entry, "ldflag": flags}), products


def builds_target(args):
    return args.action in ("build", "test") or (args.action == "run" and not args.entry)


def targets(args, root):
    if not builds_target(args):
        return [(args, {})]
    programs = root.tests if args.action == "test" else root.binaries
    selection = args.test or args.bin
    if selection:
        if selection not in programs:
            raise ValueError(f"{root.path}: unknown target {selection!r}")
        programs = {selection: programs[selection]}
    if args.action == "run" and len(programs) != 1:
        raise ValueError("select a [bin] program with --bin NAME, or use --entry for Reference")
    if args.action == "test" and not programs:
        raise ValueError(f"{root.path}: no [test] targets")
    jobs = []
    if args.action == "build" and not selection and (root.exports or root.data or args.kind or args.header or not programs):
        jobs.append(build_target(args, root, None, None))
    if args.kind is None and args.header is None:
        jobs.extend(build_target(args, root, name, entry) for name, entry in programs.items())
    if len(jobs) > 1 and (args.output or args.emit_dir):
        raise ValueError("select a single target with --bin, --test or --kind for an explicit output path")
    return jobs


def compile_project(args, packages, binary, compiler, outputs):
    waited = 0
    root = packages[-1].path
    name = None if args.cache_key is None else (packages[-1].identity, args.cache_key)
    source = args.reuse_from or args.seed_from
    seed = manifest_path(source).resolve(strict=True) if source else None
    trial = args.reuse_from is not None
    seed_report = {}
    release = wheel_identity(binary)
    while True:
        start = time.perf_counter()
        store = Store(args.cache, root, release or binary, seed=seed, trial=trial, name=name)
        try:
            if source and not seed_report:
                seed_report = dict(seed_status=store.seed_status, seed_seconds=time.perf_counter() - start)
            invoke = store.emitter(compiler) if args.action == "emit" and not trial else compiler
            with tempfile.TemporaryDirectory(prefix="vive-package-") as tmp:
                wheel = installed_wheel(store, binary, release)
                identity = wheel or [str(binary), stamp(binary)]
                result, product = build(args, packages, store, Path(tmp), invoke, identity, wheel)
            if not trial:
                expected = {kind: store.expected(kind, product) for kind in outputs}
                store.commit()
            if outputs:
                sizes = (store.publish_trial(product, outputs) if trial
                         else store.publish_products(product, expected, outputs))
                primary = "executable" if args.program else "library"
                result.update(output=str(outputs[primary]), binary_bytes=sizes[primary])
                if args.header:
                    result["header"] = str(args.header)
            break
        except CacheRace:
            waited += store.waited or 0
            continue
        finally:
            store.close()
    if args.action in ("emit", "build"):
        result.update(seed_report)
        if not trial:
            result["cache_entry"] = store.cache_entry
    if args.action == "emit":
        result["wait_seconds"] = waited
        result["check_seconds"] -= waited
        args.native.publish_sources(args.output, product)
    if args.action == "pack":
        root = packages[-1]
        out = args.output or root.path.parent / ".vive-build" / (root.name + ".vpkg")
        publish(out, product)
        result.update(output=str(out), binary_bytes=len(product))
    if args.action not in ("interface", "contract", "signature", "calls", "run", "inspect", "loops"):
        result["seconds"] = time.perf_counter() - args.started
    return result


def parse_args(args):
    p = argparse.ArgumentParser(prog="vive package")
    # argparse mistakes -1e3 for an option. Let Vive parse negative inputs verbatim.
    p._negative_number_matcher = re.compile(r"^-\.?\d")
    p.add_argument("action", choices=("build", "emit", "check", "interface", "contract", "signature", "calls", "lock", "pack", "run", "test", "deps", "inspect", "loops"))
    p.add_argument("manifest", type=Path, nargs="?", default=Path("."))
    p.add_argument("--cache", type=Path, default=Path(os.getenv("XDG_CACHE_HOME", Path.home()/".cache"))/"vive"/"packages")
    p.add_argument("--cache-key", help="share a writable package cache across checkouts")
    prior = p.add_mutually_exclusive_group()
    prior.add_argument("--reuse-from", type=Path, help="build or emit using a read-only cache snapshot")
    prior.add_argument("--seed-from", type=Path, help="initialize an empty build or emit cache from another checkout")
    p.add_argument("--feature", action="append", default=[])
    target = p.add_mutually_exclusive_group()
    target.add_argument("--entry", help="select a member for Reference execution or inspection")
    p.add_argument("--allow-local-renaming", action="store_true",
                   help="compare private local slots by position when inspecting --edits")
    p.add_argument("--explain", action="store_true", help="explain unsuccessful trials by index with --edits")
    target.add_argument("--edits", type=Path, help="inspect proposed source replacements in a JSON file")
    target.add_argument("--bin", help="select a native program by name")
    target.add_argument("--test", help="select one native test by name")
    p.add_argument("--inputs", nargs="*", default=[])
    p.add_argument("--surface", action="store_true", help="call a public module entry as declared")
    p.add_argument("--locked", action="store_true")
    p.add_argument("--profile", choices=("dev", "release"), default="release")
    p.add_argument("--target")
    p.add_argument("--thinlto", action="store_true")
    p.add_argument("--kind", choices=("static", "shared"), help="build only the selected library")
    p.add_argument("--debug-info", action="store_true", help="include source locations and named workers")
    p.add_argument("--debug", action="store_true", help="use --profile dev with --debug-info")
    p.add_argument("--sanitize", action="append", default=[], metavar="NAMES",
                   help="pass -fsanitize=NAMES to the compiler and linker and include debug info")
    p.add_argument("--cc", default=os.getenv("CC", "clang"))
    p.add_argument("--cflag", action="append", default=[])
    p.add_argument("--ldflag", action="append", default=[])
    p.add_argument("--provider-object", type=Path, action="append", default=[])
    p.add_argument("--emit-dir", type=Path)
    p.add_argument("--header", type=Path, help="write the library's public C declarations to this file")
    p.add_argument("--body", action="append", default=[],
                   help="publish a checked body by procedure name or MODULE.MEMBER, or * for all available bodies")
    p.add_argument("--no-summaries", action="store_true", help="publish only mandatory admission facts and required bodies")
    p.add_argument("-o", "--output", type=Path)
    argv = list(sys.argv[1:] if args is None else args)
    separator = argv.index("--") if "--" in argv else len(argv)
    ns = p.parse_args(argv[:separator])
    if ns.surface and (ns.action != "run" or not ns.entry):
        p.error("--surface requires run --entry MODULE.MEMBER")
    if ns.cache_key is not None and ns.reuse_from:
        p.error("--cache-key selects a writable cache and cannot be combined with --reuse-from")
    if (ns.reuse_from or ns.seed_from) and ns.action not in ("emit", "build"):
        p.error("--reuse-from and --seed-from require package build or emit")
    program_args = argv[separator+1:]
    if program_args and (ns.action not in ("run", "test") or ns.entry):
        p.error("arguments after -- require a native run or test")
    if ns.allow_local_renaming and not ns.edits:
        p.error("--allow-local-renaming requires --edits")
    if ns.explain and not ns.edits:
        p.error("--explain requires --edits")
    if ns.edits and ns.action != "inspect":
        p.error("--edits requires package inspect")
    if ns.test and ns.action != "test":
        p.error("--test requires package test")
    if ns.bin and ns.action not in ("build", "run"):
        p.error("--bin requires package build or run")
    if (ns.kind or ns.header) and (ns.bin or ns.action in ("run", "test")):
        p.error("--kind and --header select library targets")
    if ns.action == "emit" and not ns.output:
        p.error("package emit requires -o DIRECTORY")
    ns.program = None
    if ns.debug:
        ns.profile = "dev"
    ns.debug_info = ns.debug_info or ns.debug or bool(ns.sanitize)
    if ns.debug_info:
        ns.cflag += ["-g", "-fno-omit-frame-pointer", "-fno-optimize-sibling-calls"]
    if ns.sanitize:
        flags = ["-fsanitize=" + ",".join(ns.sanitize), "-fno-sanitize-recover=all"]
        ns.cflag += flags
        ns.ldflag += flags
    if ns.header and ns.action != "build":
        p.error("--header requires package build")
    # Load native planning before starting the package timers. Reader commands skip it.
    if builds_target(ns) or ns.action in ("emit", "pack", "loops"):
        from . import native

        ns.native = native
    return ns, program_args


def print_report(report):
    print(json.dumps(report, indent=2))


def main(args=None, *, compiler_path=None, report=print_report):
    ns, program_args = parse_args(args)
    ns.started = time.perf_counter()
    try:
        packages = resolve(ns.manifest, ns.feature)
        root = packages[-1]
        if ns.action == "contract":
            root.contract = None  # Inspect changes before revising the root's promises.
        lockfile = root.path.with_name("vive.lock")
        if ns.action == "lock":
            publish(lockfile, (json.dumps(lock(packages), indent=2)+"\n").encode())
            print(lockfile)
            return 0
        if ns.locked and json.loads(lockfile.read_text()) != lock(packages):
            raise ValueError(f"{lockfile} disagrees with the selected package graph")
        if ns.action == "deps":
            print(json.dumps(lock(packages), indent=2))
            return 0
        binary = Path(compiler_path or os.environ.get("VIVE_PACKAGE_CORE", CORE / ".lake/build/bin/packageCore")).resolve()
        if not binary.is_file():
            raise ValueError(f"build the Core package compiler with 'cd {CORE} && lake build packageCore'")
        jobs = targets(ns, root)
        with package_compiler(binary) as compiler:
            results = [compile_project(job, packages, binary, compiler, outputs) for job, outputs in jobs]
        if ns.action == "run" and not ns.entry:
            program = Path(results[0]["output"]).absolute()
            os.execv(program, [str(program), *program_args])
        if ns.action == "test":
            failures = 0
            for result in results:
                program = Path(result["output"]).absolute()
                code = subprocess.call([program, *program_args])
                print(f"{program.name}: exit {code}", file=sys.stderr)
                failures += code != 0
            return int(failures != 0)
        if ns.action in ("run", "signature"):
            record = results[0]
            code = 0
            if ns.surface:
                code = {"ok": 0, "err": 0, "trap": 1, "rejected": 2, "tool-error": 3}[record["status"]]
            print(json.dumps(record, separators=(",", ":"), ensure_ascii=False),
                  file=sys.stderr if code >= 2 else sys.stdout)
            return code
        report(results[0] if len(results) == 1 else {"targets": results})
        return 0
    except (ValueError, KeyError, OSError, sqlite3.Error) as e:
        print(f"vive package: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
