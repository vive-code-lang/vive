"""Show one checked package procedure, its call bindings and its effects."""
from pathlib import Path
import shlex
import sqlite3
import sys
from tempfile import TemporaryDirectory

# The installed launcher can run the driver directly in isolated mode.
if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = "tools.packages"

from .. import input_parser
from .build import compiler_binary, signature_query
from .compiler import package_compiler
from .bindings import Workers
from .contracts import signatures
from .manifest import encode, public_names, selected_member
from .review import checked_package, checked_steps, review_roots, verify


def select(project, entry):
    """Prefer the public namespace. Local selectors follow package signature's FILE#NAME."""
    root = project.packages[-1]
    image = project.images.header(root)
    if any(name == entry for name, _ in public_names(root.identity, image.get("logical", {}), "core")):
        return selected_member(root, image, entry)[0], entry
    path, sep, name = entry.rpartition("#")
    # Select a slice's authored signature, not its bounded worker and adapters.
    # Images.principal resolves the selected symbol to executable code.
    generated = {worker for group in image["slices"] for _, worker in group["entries"]}
    local = {}
    for decl in signatures(image):
        if decl["name"] in generated:
            continue
        file = decl.get("issuedIn") or decl["origin"]
        label = decl["sourceName"]
        if sep:
            if file != root.identity + "/" + path or label.rpartition(".")[2] != name:
                continue
        elif label != entry:
            continue
        # Private slices need not publish a slice interface. Their adapters
        # share the declaration, but only the bounded worker maps its first
        # window's start formal back to the authored child (Core.namedChildren).
        key = file, decl["origin"], decl["location"], label
        if key not in local or (decl["childWindows"] and
                                any(slot == decl["args"][1]["name"] for slot, _ in decl["sourceSlots"])):
            selector = file.removeprefix(root.identity + "/") + "#" + label.rpartition(".")[2]
            local[key] = decl["name"], selector
    if not local:
        raise ValueError(f"unknown package procedure {entry!r}")
    if len(local) > 1:
        choices = sorted(selector for _, selector in local.values())
        raise ValueError(f"ambiguous procedure {entry!r}: " + ", ".join(choices))
    return next(iter(local.values()))


def describe(session, project, args):
    packages, images = project.packages, project.images
    name, selector = select(project, args.entry)
    worker = images.principal(packages, name)
    workers = Workers(project)
    if worker not in workers.members:
        raise ValueError(f"no checked worker for {args.entry}")
    member = workers.members[worker]
    decl = member["signature"]
    request = signature_query(packages, images, selector)
    info = None
    if request["headers"]:
        rows = session.query("signature", request)["signatures"]
        if len(rows) == 1:
            info = rows[0]
    examples = info.pop("calls") if info else None
    body = workers.body(worker)
    result = dict(status="checked", package=packages[-1].identity, entry=args.entry, worker=worker,
                  procedure=workers.label(worker), signature=info, effects=workers.effects(worker, body, args.effects),
                  frame=dict(slots=workers.arguments(worker), success=decl["yes"], refusal=decl["no"]),
                  without_refusal=member["withoutRefusal"], may_fault=member["mayFault"], calls=workers.calls(body))
    if args.examples:
        result["examples"] = examples
    if args.callers:
        callers = []
        roots, _ = review_roots(project)
        index = project.call_index
        for caller in sorted(index.reachable(roots)):
            method = worker in index.methods.get(caller, ())
            if method or worker in index.calls.get(caller, ()):
                sites = workers.calls(body if caller == worker else workers.body(caller), worker)
                callers.append(dict(worker=caller, procedure=workers.label(caller), calls=sites, method_target=method))
        result["callers"] = callers
    if args.expanded:
        result["steps"] = checked_steps(body) if body is not None else None
        if decl["params"]:
            applications = [dict(caller=workers.label(n), types=types) for n, m in workers.members.items()
                            for callee, types in zip(m["calls"], m.get("callTypes") or ()) if callee == worker]
            result["specializations"] = dict(status="unsupported", reason="select a concrete caller of the generic",
                                             applications=applications)
        else:
            needed = project.call_index.reachable([worker])
            inspected = session.query("inspect", dict(packages=images.link_inputs(packages, needed), root=worker, inputs=[]))
            result["specializations"] = dict(status="checked", instances=inspected["instances"])
    return result


def query(args, compiler_path=None):
    binary = compiler_binary(compiler_path)
    with package_compiler(binary) as compiler, TemporaryDirectory(prefix="vive-show-") as tmp:
        with checked_package(args.project, (), binary, compiler, Path(tmp)) as (session, project, inputs, receipts):
            result = describe(session, project, args)
            verify(result["package"], inputs, receipts)
            return result


def text(report):
    yield f"{report['entry']}  {report['procedure']}  (checked)"
    info = report["signature"]
    if info:
        def role(r):
            default = "=" + r["default"] if "default" in r else ""
            return f"{r.get('mode', '')} {r['name']}:{r['type']}{default}".strip()
        for key, label in (("parameters", "inputs"), ("success", "success"), ("failure", "refusal")):
            yield label + ": " + (", ".join(map(role, info[key])) or "-")
    else:
        yield "source signature: unknown"
    frame = report["frame"]
    if not info or info["kind"] == "physical":
        yield "slots: " + encode(frame["slots"])
    yield f"live on success: {encode(frame['success'])}; refusal: {encode(frame['refusal'])}"
    yield f"without refusal: {report['without_refusal']}; may fault: {report['may_fault']}"
    effects = report["effects"]
    yield f"effects: declared={encode(effects['declared'])} ({effects['policy']}) effective={encode(effects['effective'])}"
    for row in effects.get("dependencies", ()):
        yield f"  {row['procedure']} declared={encode(row['declared'])} effective={encode(row['effective'])}"
    if "summary" in effects:
        summary = effects["summary"]
        if summary is None:
            yield "summary: unknown"
        else:
            for phase in ("during", "success", "refusal"):
                footprint = summary[phase]
                evidence = "absent" if footprint is None else encode({k: v for k, v in footprint.items() if v})
                yield f"{phase}: {evidence}"
        yield "resource flow: " + encode(effects["resource_flow"])
        yield "trust: " + encode(effects["trust"])

    def calls(sites):
        if sites is None:
            yield "  checked body unavailable"
            return
        for site in sites:
            args = []
            for arg in site["arguments"]:
                value = arg.get("literal", arg["place"])
                default = f" (default {arg['default']})" if "default" in arg else ""
                args.append(f"{arg['mode']} {arg['formal']}={value}{default}")
            types = encode(site["types"]) if site["types"] else ""
            yield (f"  pc {site['pc']}: {site['callee']}{types}({', '.join(args)}) "
                   f"success={site['success']} refusal={site['refusal']}")
    yield from calls(report["calls"])
    if report.get("callers") == []:
        yield "callers: none"
    for caller in report.get("callers", ()):
        yield "caller: " + caller["procedure"]
        yield from calls(caller["calls"])
    if "examples" in report:
        if report["examples"] is None:
            yield "examples: unsupported"
        else:
            for example in report["examples"]:
                yield example["form"] + ": " + example["text"]
    if "steps" in report:
        yield "specializations: " + encode(report["specializations"])
        if report["steps"] is not None:
            steps = report["steps"]
            yield "slots: " + encode(steps["slots"])
            for pc, ins in enumerate(steps["code"]):
                yield f"  {pc}: {encode(ins)}"
            yield "unwind: " + encode(steps["unwind"])
            yield "forgets: " + encode(steps["forgets"])


def main(args=None, *, compiler_path=None):
    args = sys.argv[1:] if args is None else args
    if "--declared" in args:
        from . import discovery
        return discovery.main(args, compiler_path)
    parser = input_parser("vive show")
    parser.epilog = "For unchecked declarations during repair: vive show [NAME] --declared --help"
    parser.add_argument("entry", metavar="ENTRY", help="export, unique local procedure or FILE#NAME")
    parser.add_argument("--project", type=Path, default=Path("."), metavar="DIR")
    parser.add_argument("--callers", action="store_true", help="show incoming calls and their bindings")
    parser.add_argument("--expanded", action="store_true", help="show checked steps, cleanup and specializations")
    parser.add_argument("--effects", action="store_true", help="include transitive requirements and checked summaries")
    parser.add_argument("--examples", action="store_true", help="include call forms from the signature reader")
    parser.add_argument("--json", action="store_true")
    ns = parser.parse_args(args)
    try:
        result = query(ns, compiler_path)
    except (ValueError, OSError, KeyError, sqlite3.Error) as error:
        if ns.json:
            print(encode(dict(status="rejected", message=str(error))), file=sys.stderr)
        else:
            print(f"vive show: {error}", file=sys.stderr)
            path, sep, name = ns.entry.rpartition("#")
            cmd = ["vive", "show", name, "--declared", "--project", str(ns.project)]
            if sep:
                cmd.extend(["--file", path])
            print(f"For an unchecked declaration, try {shlex.join(cmd)}", file=sys.stderr)
        return 2
    print(encode(result) if ns.json else "\n".join(text(result)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
