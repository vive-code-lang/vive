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
from .admission import admit, installed_wheel, source_request, wheel_identity
from .cache import CacheRace, Store, publish, stamp
from .compiler import package_compiler, write
from .contracts import (declaration_name, defining_types, procedure_key, public_interface,
                        selected_workers, selection_index, selection_paths, signature_key, signatures)
from .images import bounded_worker, method_targets, supplier_order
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
        entry, module = selected_member(root, images.header(root), entry)
        if args.action in ("inspect", "calls"):
            slices = (s for pkg in reversed(packages) for s in images.header(pkg)["slices"])
            entry = next((bounded_worker(s) for s in slices if s["source"]["name"] == entry), entry)
    if args.action == "calls":
        return images.call_graph(packages, entry), None
    if args.action in ("contract", "signature"):
        request = declaration_query(packages, images, args.entry, contract=args.action == "contract")
        return session.query(args.action, request), None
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


def operand_headers(owners, public, logical):
    """One public header per distinct annotation that could expose an erased operand."""
    exposed = {n for m in logical.values() for n in m["nominals"].values()}
    seen = set()
    selected = []
    for file, _ in owners.values():
        for d in file["declarations"]:
            proc = d["procedure"]
            if not proc or declaration_name(proc["name"]) not in public:
                continue
            annotations = {t for t in frame_annotations(proc["frame"]) if t and "#" in t}
            if any(n not in exposed for t in annotations - seen for n in LINKED_TYPE.findall(t)):
                selected.append(proc["name"])
                seen.update(annotations)
    return selected


def declaration_query(packages, images, entry, *, contract):
    """Read each defining header once even if several exports select it."""
    root = packages[-1]
    logical = images.logical_interfaces(packages)
    request = dict(identity=root.identity, logical=logical, entry=entry)

    def symbols(field, key=entry):
        return {s for n, s in public_names(root.identity, logical, field) if key is None or key == n}

    needed = symbols("core")
    selected_types = symbols("nominals") if contract else set()
    table = entry.partition("::")[0] if entry is not None else None
    nominals = contract and bool(selected_types or symbols("tables", table) or symbols("codes"))
    if selected_types:
        needed.update(worker for m in logical.values() if m["package"] == root.identity
                      for key, methods in m["inherent"].items() if key in selected_types
                      for worker in methods.values())
    targets = set()
    templates = symbols("templates")
    requested_templates = templates.copy()
    request.update(templates=[], templateBindings=[])
    if contract:
        request.update(units=[], publicSlots=[])
        public = set()
        dispatch = needed.copy()
        # Definition headers can refer to imported storage without calling a worker.
        nominals = nominals or bool(templates)
        if needed:
            # Load the workers and storage that carry host grants.
            paths = images.store.derive("selection-paths", root.key, "admission-graph",
                                        lambda: selection_paths([selection_index(images, pkg) for pkg in packages]))
            reached = selected_workers(paths, needed.intersection(paths))
            needed.update(reached)
            nominals = nominals or bool(reached)
            # A generic storage frame can be reachable without a host grant.
            if reached and any(m["abi"]["grants"] and m["signature"]["name"] in reached
                               for pkg in reversed(packages) for m in images.header(pkg)["members"]):
                # Public frames can expose a provider's operand type even
                # when the requested entry never calls those workers.
                for module in logical.values():
                    public.update(module["core"].values())
                    public.update(w for methods in module["inherent"].values() for w in methods.values())
                    templates.update(module["templates"].values())
        visible = {s for _, s in public_names(root.identity, logical, "nominals")}
    else:
        request.update(headers=[], loanRoots=[])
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
    wanted_headers = set()
    for pkg in supplier_order(reversed(packages)):
        if not needed and not templates and not targets and not nominals:
            break
        image = images.header(pkg)
        if contract:
            unit = dict(headers=[], slices=[], members=[], methods=image["methods"], residents=[], records=[])
            request["units"].append(unit)
            if routes := image.get("routes"):
                unit["routes"] = [r for r in routes if r[0] in needed]
            # A dependency can extend the selected method. Its associated
            # types need not appear in any slot of the generic frame.
            for n, row in unit["methods"]:
                if n not in dispatch:
                    continue
                needed.update(method_targets(row))
                nominals = nominals or bool(row["families"] or row.get("receivers")) or any(
                    isinstance(t, dict) for ts, _ in row["targets"] for t in ts)
        if templates:
            # Keep every definition of a selected key in this image. The
            # compiler applies the same collision rule on import and query.
            # Unselected callable headers contribute public operand types.
            # Only a requested definition needs its statement rows.
            rows = [(key, form if key in requested_templates else dict(form, body=[]))
                    for key, form in image.get("templates", ()) if key in templates
                    and (key in requested_templates or form["statements"] or form.get("signature"))]
            request["templates"].extend(rows)
            files = {row["file"] for _, row in rows if contract or row["statements"]}
            request["templateBindings"].extend(s for s in image.get("templateBindings", ()) if s[0] in files)
            templates.difference_update(key for key, _ in rows)
        if not needed and not targets and not nominals:
            continue
        checked = [s for s in signatures(image) if s["name"] in needed]
        names = {s["name"] for s in checked}
        headers = {signature_key(s) for s in checked}
        if contract:
            slices = [s for s in image["slices"] if s["source"]["name"] in names]
            # An exclusive worker has hidden coordinate slots. The compiler
            # projects its grants and effects onto the public slice arguments.
            workers = names | {bounded_worker(s) for s in slices}
            selected = []
            for member in image["members"]:
                frame = member["signature"]
                if frame["name"] in workers:
                    selected.append(member)
                elif frame["name"] in public:
                    request["publicSlots"].extend(a["ty"] for a in frame["args"] if isinstance(a["ty"], dict))
            # A grant or a default condition uses the callee's frame, which
            # can belong to a private helper or a different package.
            for m in selected:
                for use in m["requirements"]:
                    targets.update(app["name"] for app in use["selectedBodies"])
                    targets.update(row["call"]["name"] for row in use["goal"].values() if "call" in row)
            targets.difference_update(workers)
            if targets:
                slices.extend(s for s in image["slices"] if s["source"]["name"] not in names
                              and any(worker in targets for _, worker in s["entries"]))
                adapters = {worker for s in slices for _, worker in s["entries"]}
                for m in image["members"]:
                    d = m["signature"]
                    if d["name"] in targets:
                        targets.remove(d["name"])
                        if d["childWindows"] or d["name"] in adapters:
                            selected.append(m)
            unit.update(members=selected, slices=slices)
            if names and not nominals:
                declarations = [m["signature"] for m in selected] + [s["source"] for s in slices]
                slots = [a["ty"] for d in declarations for a in d["args"]]
                physical = set(LINKED_TYPE.findall(json.dumps(slots)))
                written = (p for file in image["headers"] for d in file["declarations"]
                           if (p := d["procedure"]) and procedure_key(file, d) in headers)
                # Storage expansion can hide even a public alias from the checked slots.
                nominals = not physical <= visible or not annotated_names(written) <= physical
            if nominals:
                unit["records"] = image["records"]
        else:
            request["loanRoots"].extend(loan_roots(checked, "name"))
        wanted_headers.update(headers)
        output = unit["headers"] if contract else request["headers"]
        for file in image["headers"]:
            owners.setdefault(file["file"], (file, output))
        needed.difference_update(names)
    operands = set()
    if contract and public:
        operands.update(images.store.derive("operand-headers", root.key, "admission-graph",
                                            lambda: operand_headers(owners, public, logical)))
    # Source and archive imports can share a supplier. Read each file once.
    for file, output in owners.values():
        # An implementation can replace the call while the method
        # still supplies the checked interface.
        rows = []
        for d in file["declarations"]:
            proc = d["procedure"]
            if proc:
                if procedure_key(file, d) not in wanted_headers and proc["name"] not in operands:
                    continue
            elif not nominals:
                continue
            rows.append(d)
        if rows:
            output.append(dict(file, declarations=rows) if contract else (file["frameNames"], rows))
    if contract:
        request["publicSlots"] = list({repr(ty): ty for ty in request["publicSlots"]}.values())
        # A receiver binding can consume a type argument. Keep the original
        # dispatch table for typed calls, including extensions from other images.
        dispatch.update(n for unit in request["units"] for m in unit["members"] if m.get("callTypes")
                        for n, args in zip(m["calls"], m["callTypes"]) if args)
        for unit in request["units"]:
            unit["methods"] = [(n, row) for n, row in unit["methods"] if n in dispatch]
    else:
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
                   help="compare private local slots by position when inspecting --edits")
    p.add_argument("--explain", action="store_true", help="explain unsuccessful trials by index with --edits")
    target.add_argument("--edits", type=Path, help="inspect proposed source replacements in a JSON file")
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
                   help="publish a checked body by procedure name or MODULE.MEMBER, or * for all available bodies")
    p.add_argument("--no-summaries", action="store_true", help="publish only mandatory admission facts and required bodies")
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
