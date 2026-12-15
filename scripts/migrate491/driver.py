"""Propose a draft 491 migration and check the complete replacement before writing."""
import argparse
from collections import Counter, defaultdict
import difflib
from functools import cache
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from . import (assignments, braced, builtins, byte_index, call_order, calls, captures, collections, conditions, embedded, forwarding, imports,
               interfaces, literals, loops, methods, mixed, names, namespaces, native, numbers, packages, parallel, policies,
               products, returns, sdk_fragments, sdk_values, signatures, spawn, substitutions, templates, values)
from .build import ROOT, observer
from .draft import Draft, observe_files
from .edits import Source, source_lines
from .project import import_dependencies, locate_sources, observe_project, same_roles

FRAME_RULES = (byte_index, call_order, calls, conditions, forwarding, names, literals, methods, imports,
               numbers, parallel, returns)
LINE_RULES = (builtins, interfaces, native, policies, products, signatures, spawn, substitutions,
              templates, namespaces)


def rewrite_statements(src, statements):
    rows = list(statements)
    assignments.initializers(src, rows)
    loops.rewrite(src, rows)


def rewrite(src, module):
    signatures.input_groups(src)
    if src.braced:
        rewrite_statements(src, braced.statements(src.tokens))
        return values.rewrite(src, module)
    braced.indented(src)
    blocks = braced.worker_blocks(src) | embedded.rewrite(src)
    rows = defaultdict(list)
    for token in src.tokens:
        rows[token.line].append(token)
    rewrite_statements(src, (part for n, row in rows.items() for part in blocks.get(n, (row,))))
    assignments.rewrite(src, rows, blocks)
    for rule in LINE_RULES:
        rule.rewrite(src)
    return ()


def is_project(paths):
    return len(paths) == 1 and (paths[0].is_dir() or paths[0].suffix in (".toml", ".vpkg"))


def propose(paths, draft, features=(), libraries=(), *, vive=ROOT / "vive", arithmetic="checked"):
    if is_project(paths):
        if libraries:
            raise ValueError("project sources select providers in the manifest")
        manifests, files = observe_project(paths[0], draft, features)
    else:
        manifests, files = {}, observe_files(paths, draft, libraries)
    sdk_values.attach(files, draft.resolve(), paths[0].resolve().parent, manifests)

    @cache
    def standard(path):
        return current(vive, ["signature", ROOT / path])

    results = collections.set_results(files, manifests)
    pairs = packages.bind_catalogs(files, manifests) if manifests else {}
    workers = captures.rewrite(files, sdk_fragments.bind(files, standard))
    spawn.propagate(files, workers)
    numbers.skipped_receivers(files)
    for src in files.values():
        imports.prepare(src)
        numbers.type_arguments(src)
    # Resolve storage and provider names before reading each value signature.
    if manifests:
        for src in files.values():
            if not src.adapter:
                import_dependencies(src, manifests)
    interfaces.qualified_aliases(files, manifests)
    for src in files.values():
        src.standard = standard
        for rule in FRAME_RULES:
            rule.rewrite(src)
    collections.generated_inputs(files)
    bodies = {path: values.prepare(src, arithmetic) for path, src in files.items() if src.braced}
    mixed.frame_entries(files, bodies, manifests)
    for src in files.values():
        modules = rewrite(src, bodies.get(src.path))
        if manifests and src.adapter:
            manifests[src.manifest].modules.update(sdk_values.workers(src))
        if manifests and modules:
            manifests[src.manifest].modules.update(modules)
            if "result" in modules:
                src.dependency_names["Result"] = "std.result.Result"
    files = files | signatures.parameter_groups(files) | results
    for path, selection in manifests.items():
        src = Source(path, path.read_bytes().decode())
        forwarded = packages.native_exports(src, selection, files)
        packages.manifest(src, sorted(selection.modules), files, selection.dependencies,
                          selection.relocated, features=selection.package["features"], pairs=pairs,
                          forwarded=forwarded, native=selection)
        files[path] = src
    return files, {path: src.apply() for path, src in files.items()}


def current(vive, args):
    run = subprocess.run([vive, *args], text=True, capture_output=True)
    if run.returncode:
        raise ValueError(run.stderr.strip() or run.stdout.strip() or
                         f"{vive} exited with status {run.returncode}")
    return json.loads(run.stdout)


def check_files(vive, paths, files, result):
    overlay = {str(path): text for path, text in result.items()}
    with subprocess.Popen([vive, "serve"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as compiler:
        def request(operation, path):
            data = dict(operation=operation, path=str(path), source=result[path], files=overlay)
            compiler.stdin.write(json.dumps(data, ensure_ascii=False) + "\n")
            compiler.stdin.flush()
            reply = compiler.stdout.readline()
            if not reply:
                raise ValueError(f"{vive} exited during {operation} with status {compiler.wait()}")
            response = json.loads(reply)
            if "error" in response:
                raise ValueError(reply.strip())
            return response["result"]

        for path, src in files.items():
            if not isinstance(src, Draft):
                continue
            if path in paths:
                request("check", path)
            compare_signatures(src, request("signature", path)["signatures"])
    if compiler.returncode:
        raise ValueError(f"{vive} exited with status {compiler.returncode}")


def frame_roles(signature, roles):
    """Use each role's declared slot type, including its loan origins.

    The logical lists spell a reference or dimension as the caller writes
    it. The frame already supplies the draft's explicit type application.
    """
    types = {}
    for entry in signature.get("frame", {}).get("entry", ()):
        slot, colon, ty = entry.partition(":")
        if colon:
            types[slot.rsplit(" ", 1)[-1].removesuffix("?")] = ty
    return [dict(role, type=types.get(role["name"], role["type"])) for role in roles]


def mask_roles(mask):
    slots = []
    for entry in mask:
        slot, colon, ty = entry.partition(":")
        slots.append(dict(name=slot + colon, type=ty))
    return slots


def lost_parameter(old, new):
    """A draft binder could capture a declared type in an earlier role."""
    def variables(signature, role):
        parameters = signature["type_params"]
        names = re.findall(r"[\w.]+", role["type"].replace("::", "."))
        return Counter(parameters.index(n) for n in names if n in parameters)

    return any(a["type"] != b["type"] and variables(old, a) - variables(new, b)
               for edge in ("parameters", "success", "failure")
               for a, b in zip(frame_roles(old, old[edge]), frame_roles(new, new[edge])))


def compare_signatures(src, signatures, prefix="", private=None, changed_grants=()):
    visible = {s["name"]: s for s in signatures if s["scope"] != "imported"}
    module = None
    authored = [s for s in src.signatures if s["name"] not in src.shared_roles]
    for old in [*authored, *src.shared_roles.values()]:
        if old["scope"] != "local" or not (old["public"] or old["type_params"]):
            continue
        if not src.braced:
            old = builtins.slice_roles(src, old)
        name = getattr(src, "package_members", {}).get(old["name"], prefix + old["name"])
        new = private(old["name"]) if private and not old["public"] else visible.get(name)
        site = old["declaration"]
        pos = src.offset(site["line"], site["column"]) if site["file"] == str(src.path) else 0
        if new and old["type_params"] and lost_parameter(old, new):
            src.review(pos, f"{name} no longer uses its type parameter in a shared role. "
                       "Rename the earlier type or import the role from a file where the parameter is unbound.")
            continue
        if not old["public"]:
            continue
        if not new or not new["public"]:
            src.review(pos, f"the public declaration {name} is missing")
            continue
        if name in changed_grants:
            src.review(pos, f"{name} changed frame issuers or field order. Check the frame imports.")
        if old["kind"] in ("function", "provider"):
            module = module or values.Module(src.request({"operation": "migration"}), src.signatures)
            params = []
            parents = module.parents.get(old["name"], ())
            for field in old["parameters"]:
                mode = field["mode"]
                ty = module.type(field["type"], mode, old["type_params"])
                if field["name"] in parents:
                    ty = "&" + ty
                params.append(dict(field, type=ty, mode="read" if mode == "view" else mode))
            result = module.type(old["success"][0]["type"], binders=old["type_params"])
            old = dict(old, parameters=params, success=[{"name": "", "type": result}])
            if src.adapter and (loan := module.residents.get(old["name"])):
                # Generated SDK wrappers lend the success directly to their caller.
                parent = params[loan["parentInput"]]["name"]
                cell, code = module.functions[old["name"]]["result"]["Result"]
                cell, code = module.lexical(cell), module.lexical(code)
                names = {t.text for t in src.tokens}
                old["success"] = [dict(name=values.fresh(names, "resident"), type=cell + "@" + parent)]
                old["failure"] = [dict(name=values.fresh(names, "issue"), type=code)]
        fields = ["type_params", "parameters", "success", "failure"]
        if old["kind"] == "physical":
            fields.append("frame")
        for field in fields:
            expected, actual = old[field], new.get(field)
            if expected == actual:
                continue
            if field in ("parameters", "success", "failure") and actual is not None:
                if same_roles(expected, frame_roles(new, actual), src, old["type_params"]):
                    continue
            if field == "frame" and actual is not None and expected.keys() == actual.keys():
                if all(same_roles(mask_roles(expected[k]), mask_roles(actual[k]), src, old["type_params"])
                       for k in expected):
                    continue
            src.review(pos, f"{name} changed {field} from {expected} to {actual}")


def check_project(vive, path, files, result, features):
    from core.tools.packages.build import package_reader
    from core.tools.packages.manifest import manifest_path, public_names, resolve

    # Relative imports and sibling package paths keep their directory structure.
    core = Path(vive).resolve().parent / "core"
    with tempfile.TemporaryDirectory(prefix="vive-migrate-") as tmp, package_reader(Path(tmp), core=core) as reader:
        staging = Path(tmp).resolve()

        copies = {file: staging / file.relative_to(file.anchor) for file in result}

        @cache
        def proposed(manifest, features):
            # Check dependency paths and Git pins in their original locations.
            graph = resolve(manifest, features, manifests=copies)
            for package in graph:
                if dest := copies.get(package.path):
                    locate_sources(package)
                    if package.contract:
                        package.contract = str(package.path.parent / package.contract)
                    package.path = dest
            return graph

        def read(action, manifest, features, *, entry=None):
            try:
                graph = proposed(manifest, tuple(features))
                return reader(action, graph, entry=entry)
            except ValueError as error:
                raise ValueError(str(error).replace(str(staging) + os.sep, os.sep)) from error

        @cache
        def grants(manifest, features):
            api = read("interface", manifest, features)
            return {name: [slot["brand"] for slot in proc[0]["args"] if "brand" in slot]
                    for name, key in public_names(api["package"], api["modules"], "core")
                    if (proc := api["contracts"].get("proc/" + key))}

        for file, text in result.items():
            dest = copies[file]
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_bytes(text.encode())
        read("check", manifest_path(path).resolve(), features)
        checked = {}
        for file, src in files.items():
            if not isinstance(src, Draft):
                continue
            query = ("signature", src.manifest, src.features)
            if src.manifest not in checked:
                checked[src.manifest] = read(*query)["signatures"]

            def private(name):
                entry = f"{file.relative_to(src.manifest.parent).as_posix()}#{name}"
                row, = read(*query, entry=entry)["signatures"]
                return row

            # A reexport and a new local frame can have identical mask spellings.
            issued = {p["sourceName"]: p["grants"] for p in src.procedures if p["grants"] and not p["private"]}
            actual = grants(src.manifest, tuple(src.features)) if issued else {}
            changed = {name for name, slots in issued.items() if slots != actual.get(name)}
            compare_signatures(src, checked[src.manifest], src.module_prefix, private, changed)


def show_diff(path, source, output):
    name = os.path.relpath(path)
    for line in difflib.unified_diff(source_lines(source), source_lines(output),
                                     fromfile="a/" + name, tofile="b/" + name):
        sys.stdout.write(line)
        if not line.endswith("\n"):
            sys.stdout.write("\n\\ No newline at end of file\n")


def main(argv, *, draft=None, vive=ROOT / "vive"):
    parser = argparse.ArgumentParser(prog="vive migrate", description=__doc__)
    parser.add_argument("paths", metavar="FILE|PROJECT", nargs="+", type=Path)
    parser.add_argument("--feature", action="append", default=[], help="select a package feature")
    parser.add_argument("--core-library", metavar="FILE", action="append", default=[], type=Path,
                        help="select an explicit draft provider for the input files")
    parser.add_argument("--arithmetic", choices=("checked", "trap"), default="checked",
                        help="select implicit arithmetic for standalone braced value functions")
    parser.add_argument("--write", action="store_true",
                        help="update files and their local dependencies after all checks succeed")
    args = parser.parse_args(argv)
    project = is_project(args.paths)
    paths = args.paths if project else [path.resolve() for path in args.paths]
    try:
        files, result = propose(paths, draft or observer(), args.feature, args.core_library,
                                vive=vive, arithmetic=args.arithmetic)
        if any(getattr(src, "implicit_values", ()) for src in files.values()):
            print(f"Using {args.arithmetic} arithmetic for standalone value functions. "
                  "Draft 491 reported some failed checks as trap in standalone runs and err in slot calls. "
                  "--arithmetic checked preserves refusal. --arithmetic trap selects faults that bypass "
                  "failure handlers and can change cleanup and worker safety.", file=sys.stderr)
        before = {path: "" if src.adapter else src.text for path, src in files.items()}
        changed = sorted(path for path in files if result[path] != before[path])
        if not args.write:
            for path in changed:
                show_diff(path, before[path], result[path])
        if not any(src.issues for src in files.values()):
            if project:
                check_project(vive, paths[0], files, result, args.feature)
            else:
                check_files(vive, paths, files, result)
        issues = [reason for src in files.values() for reason in src.issues]
        if issues:
            raise ValueError("\n".join(dict.fromkeys(issues)))
        if args.write:
            for path in changed:
                path.write_bytes(result[path].encode())
            print(f"Updated {len(changed)} file" + ("." if len(changed) == 1 else "s."))
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        print(f"vive migrate: {err}", file=sys.stderr)
        return 1
    return 0
