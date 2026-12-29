"""Incremental Core package admission, native compilation and linking."""
import argparse
from collections.abc import Callable
from contextlib import contextmanager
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

from .. import input_parser
from .admission import admit, installed_wheel, wheel_identity
from .cache import CacheRace, Store, publish, stamp
from .compiler import package_compiler, write
from .contracts import declaration_name, defining_types, procedure_key, public_interface, signature_key, signatures
from .images import UNIT_FIELDS, supplier_order
from .manifest import SDK_ROOT, lock, manifest_path, selected_member, public_names, resolve
from .regions import Regions

CORE = SDK_ROOT
LINKED_TYPE = re.compile(r"#`mixed_\w+")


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

    def contract(self, packages, images, entry):
        # Bodies can change without changing any input to the publication reader.
        store, key = self.store, packages[-1].key
        headers = [[p.key, store.expected("header", p.key), store.expected("logical", p.key)] for p in packages]
        inputs = [self.identity, headers]
        saved = store.json("contract-index", key)
        if saved and saved[0] == inputs:
            rows = saved[1]
        else:
            report = self.query("contract", contract_query(packages, images))
            # Numbered rows survive renames. Preserve the issuer's order both
            # within each row and in the public name index.
            rows = {name: f"contract:{i}" for i, name in enumerate(report)}
            for name, slot in rows.items():
                value = json.dumps(report[name], separators=(",", ":"), ensure_ascii=False)
                store.save_if_changed(slot, key, value)
            store.save("contract-index", key, json.dumps([inputs, rows], separators=(",", ":"), ensure_ascii=False))
        if entry is not None and entry not in rows:
            raise ValueError(f"no public contract for {entry}")
        names = rows if entry is None else [entry]
        return {name: store.json(rows[name], key) for name in names}

    def admit(self, packages, *, located):
        return admit(packages, self.compiler, self.identity, self.store, self.work, self.stats,
                     located=located, wheel=self.wheel)


def build(args, packages, store, work, compiler, compiler_id, wheel):
    root = packages[-1]
    stats = dict(checked=[], reused=[], admitted_packages=[], refreshed_packages=[], planned=[], optimized=[], objects=[], imported_bodies={},
                 linked=False, plan_rebuilt=False, plan_workers=0, packages=[p.identity for p in packages])
    session = Session(store, work, compiler, compiler_id, wheel, stats)
    if args.action == "inspect" and (args.edits or args.proposal):
        from .replacements import inspect_edits

        return inspect_edits(args, packages, session)
    located = args.debug_info or args.action == "loops" or bool(args.emit_dir)
    project = session.admit(packages, located=located)
    images = project.images
    entry = args.entry
    if entry and args.action in ("run", "inspect", "calls"):
        entry, module = selected_member(root, images.header(root), entry)
        if args.action in ("inspect", "calls"):
            entry = images.principal(packages, entry)
    if args.action == "calls":
        return images.call_graph(packages, entry), None
    if args.action == "contract":
        return session.contract(packages, images, entry), None
    if args.action == "signature":
        return session.query("signature", signature_query(packages, images, entry)), None
    stats["check_seconds"] = time.perf_counter() - args.started
    if args.action == "interface":
        return public_interface(project), None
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
        if args.action == "run":
            query["nominals"] = list(module["nominals"].items())
            query["bodySelectors"] = list(body_selectors(project, needed))
        if args.action == "run" and data.versions:
            refs = {r for p in packages for n, names in images.header(p).get("dataReads", {}).items()
                    if n in needed for r in names}
            query["byteFiles"] = data.files(sorted(refs))
        return session.query(args.action, query), None
    return args.native.NativeBuild(session, args, project, data).run()


def body_selectors(project, needed):
    """Use a packed provider's published name when Reference needs a body."""
    for pkg in project.packages:
        if not pkg.binary:
            continue
        header = project.images.header(pkg)
        missing = {m["signature"]["name"] for m in header["members"] if not m["hasBody"]} & needed
        if not missing:
            continue
        columns = {}
        for symbol in missing:
            parent, dot, field = symbol.rpartition(".")
            if dot:
                columns.setdefault(parent, []).append(field)

        def candidates():
            yield from public_names(pkg.identity, header["logical"], "core")
            for name, owner in public_names(pkg.identity, header["logical"], "tables"):
                yield name, owner
                for field in columns.get(owner, ()):
                    yield name + "." + field, owner + "." + field

        for label, symbol in candidates():
            if symbol not in missing:
                continue
            try:
                selected, _ = selected_member(pkg, header, label, bodies=project.call_index)
            except ValueError:
                # A module member and a table column can share this path.
                continue
            if selected == symbol:
                yield symbol, (pkg.identity, label)
                missing.remove(symbol)


def frame_annotations(frame):
    for field in frame["entry"]:
        if "slot" in field:
            yield field["slot"]["formal"].get("type")
        elif "group" in field:
            yield field["group"]["marker"]
    yield from frame["ok"]["fields"]
    yield from frame["err"]["fields"]


def annotated_names(procedures):
    return {n for proc in procedures for ty in frame_annotations(proc["frame"])
            if ty and "#" in ty for n in LINKED_TYPE.findall(ty)}


def hidden_type_names(packages, images, request):
    """Find defining labels for linked types with no published spelling."""
    wanted = annotated_names(d["procedure"] for _, rows in request["headers"] for d in rows)
    wanted.update(key for bindings, _ in request["headers"] for _, key in bindings)
    for _, family in request["templates"]:
        if signature := family.get("signature"):
            wanted.update(LINKED_TYPE.findall(json.dumps(signature)))
    for _, scope in request["templateBindings"]:
        wanted.update(scope.get("nominals", {}).values())
    if not wanted:
        return
    for scope in request["logical"].values():
        wanted.difference_update(scope["nominals"].values())
    for pkg in reversed(packages):
        if not wanted:
            return
        for key, label in defining_types(images.header(pkg), wanted):
            wanted.remove(key)
            yield key, label


def loan_roots(signatures, key):
    """Supply each checked worker, even when it has no exact lender."""
    for sig in signatures:
        roots = [(a["name"], a["loanFrom"]) for a in sig["args"]
                 if a.get("loanFrom") is not None and not a["otherOrigins"] and a.get("secondView") is None]
        yield sig[key], roots


def case_slots(packages, images, local, label):
    """Use checked types so a transparent alias keeps its variant cases."""
    slots = {}
    for sig in local:
        for slot in sig["args"]:
            ty = slot["ty"]
            if isinstance(ty, dict) and "named" in ty:
                slots.setdefault(ty["named"]["name"], []).append(slot["name"])
    for pkg in reversed(packages):
        if not slots:
            break
        for record in images.header(pkg)["records"]:
            if names := slots.pop(record["name"], None):
                if any(tag == label for tag, _ in record["cases"]):
                    yield from names


def contract_query(packages, images):
    """Use the same complete declaration units as the approval reader."""
    headers = [images.header(pkg) for pkg in supplier_order(reversed(packages))]
    return dict(identity=packages[-1].identity, logical=images.logical_interfaces(packages),
                units=[dict({field: image[field] for field in UNIT_FIELDS}, selectorTypes=image.get("selectorTypes"))
                       for image in headers],
                templates=[row for image in headers for row in image.get("templates", ())],
                templateBindings=[row for image in headers for row in image.get("templateBindings", ())],
                entry=None)


def signature_query(packages, images, entry):
    """Read the selected templates and defining headers in supplier order."""
    root = packages[-1]
    logical = images.logical_interfaces(packages)
    request = dict(identity=root.identity, logical=logical, entry=entry, headers=[],
                   loanRoots=[], templates=[], templateBindings=[])

    def symbols(field):
        return {s for n, s in public_names(root.identity, logical, field) if entry is None or n == entry}

    needed = symbols("core")
    templates = symbols("templates")
    if entry and "#" in entry:
        path, _, label = entry.rpartition("#")
        file = root.identity + "/" + path
        image = images.header(root)
        local = [s for s in signatures(image) if (s.get("issuedIn") or s["origin"]) == file
                 and s["sourceName"].rsplit(".", 1)[-1] == label]
        request["caseSlots"] = list(case_slots(packages, images, local, label))
        request["loanRoots"].extend(loan_roots(local, "sourceName"))
        for h in image["headers"]:
            if h["file"] != file:
                continue
            request["issuer"] = h["file"]
            for d in h["declarations"]:
                if p := d["procedure"]:
                    name = d.get("sourceName") or declaration_name(p["name"])
                    if name.rsplit(".", 1)[-1] == label:
                        request["headers"].append(([], [d]))
    owners = {}
    wanted = set()
    for pkg in supplier_order(reversed(packages)):
        if not needed and not templates:
            break
        image = images.header(pkg)
        if templates:
            rows = [(k, form) for k, form in image.get("templates", ()) if k in templates]
            request["templates"].extend(rows)
            files = {form["file"] for _, form in rows if form["statements"]}
            request["templateBindings"].extend(row for row in image.get("templateBindings", ()) if row[0] in files)
            templates.difference_update(k for k, _ in rows)
        if not needed:
            continue
        checked = [s for s in signatures(image) if s["name"] in needed]
        request["loanRoots"].extend(loan_roots(checked, "name"))
        wanted.update(signature_key(s) for s in checked)
        for file in image["headers"]:
            owners.setdefault(file["file"], file)
        needed.difference_update(s["name"] for s in checked)
    for file in owners.values():
        rows = [d for d in file["declarations"] if d["procedure"] and procedure_key(file, d) in wanted]
        if rows:
            request["headers"].append((file["frameNames"], rows))
    request["hiddenTypes"] = list(hidden_type_names(packages, images, request))
    return request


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
    # Publication must never run inside the cache transaction's retry loop.
    if args.action == "inspect" and (args.edits or args.proposal):
        product()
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
    p = input_parser("vive package")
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
                   help="compare private local slots by position; repeat with --proposal if used for --edits")
    p.add_argument("--explain", action="store_true", help="explain unsuccessful trials by index with --edits")
    target.add_argument("--edits", type=Path, help="inspect proposed source replacements in a JSON file")
    target.add_argument("--proposal", type=Path, metavar="REPORT", action="append",
                        help="recheck and preview the selection in a saved --edits report")
    p.add_argument("--apply", action="store_true",
                   help="write a rechecked --proposal (per-file replacement, not a multi-file transaction)")
    target.add_argument("--bin", help="select a native program by name")
    target.add_argument("--test", help="select one native test by name")
    p.add_argument("--inputs", nargs="*", default=[])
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
                   help="publish a checked body by exported name, MODULE.MEMBER or worker key, or * for all available bodies")
    p.add_argument("-o", "--output", type=Path)
    argv = list(sys.argv[1:] if args is None else args)
    separator = argv.index("--") if "--" in argv else len(argv)
    ns = p.parse_args(argv[:separator])
    if ns.cache_key is not None and ns.reuse_from:
        p.error("--cache-key selects a writable cache and cannot be combined with --reuse-from")
    if (ns.reuse_from or ns.seed_from) and ns.action not in ("emit", "build"):
        p.error("--reuse-from and --seed-from require package build or emit")
    program_args = argv[separator+1:]
    if program_args and (ns.action not in ("run", "test") or ns.entry):
        p.error("arguments after -- require a native run or test")
    if ns.proposal:
        if len(ns.proposal) != 1:
            p.error("select exactly one --proposal report")
        ns.proposal = ns.proposal[0]
    if ns.apply and (not ns.proposal or "--apply" not in argv[:separator]):
        p.error("writing requires --proposal REPORT --apply")
    if ns.allow_local_renaming and not (ns.edits or ns.proposal):
        p.error("--allow-local-renaming requires --edits or --proposal")
    if ns.explain and not ns.edits:
        p.error("--explain requires --edits")
    if (ns.edits or ns.proposal) and ns.action != "inspect":
        p.error("--edits and --proposal require package inspect")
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


def compiler_binary(compiler_path=None, *, core=CORE):
    binary = Path(compiler_path or os.environ.get("VIVE_PACKAGE_CORE", core / ".lake/build/bin/packageCore")).resolve()
    if not binary.is_file():
        raise ValueError(f"build the Core package compiler with 'cd {core} && lake build packageCore'")
    return binary


@contextmanager
def package_reader(cache, *, core=CORE):
    """Check resolved package graphs and read signatures with one compiler session."""
    binary = compiler_binary(core=core)
    with package_compiler(binary) as compiler:
        def read(action, packages, *, entry=None):
            args, _ = parse_args([action, str(packages[-1].path)])
            args.cache, args.entry = cache, entry
            args.started = time.perf_counter()
            try:
                return compile_project(args, packages, binary, compiler, {})
            except (ValueError, KeyError, OSError, sqlite3.Error) as e:
                raise ValueError(f"vive package: {e}") from e

        yield read


def print_report(report):
    print(json.dumps(report, indent=2))


def main(args=None, *, compiler_path=None, report=print_report):
    ns, program_args = parse_args(args)
    ns.started = time.perf_counter()
    if ns.edits or ns.proposal:
        ns.capture_started = time.time_ns()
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
        binary = compiler_binary(compiler_path)
        if ns.edits or ns.proposal:
            ns.compiler = binary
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
            print(json.dumps(results[0], separators=(",", ":"), ensure_ascii=False))
            return int(results[0].get("status") == "trap")
        report(results[0] if len(results) == 1 else {"targets": results})
        return 0
    except (ValueError, KeyError, OSError, sqlite3.Error) as e:
        print(f"vive package: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
