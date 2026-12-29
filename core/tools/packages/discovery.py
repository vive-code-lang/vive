"""Read current declarations without package admission or cached interfaces."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import tomllib

from .. import input_parser
from .build import compiler_binary
from .compiler import package_compiler, write
from .manifest import check_language, dependency_path, manifest_path, source_selection
from .replacements import open_regular


MAX_FILES = 64
MAX_BYTES = 8 << 20
MAX_DIAGNOSTICS = 32


def snapshot(path, budget):
    with open_regular(path) as (stream, info):
        if info.st_size > budget:
            raise ValueError(f"{path}: declaration discovery exceeds {MAX_BYTES} input bytes")
        data = stream.read(budget + 1)
    if len(data) > budget:
        raise ValueError(f"{path}: declaration discovery exceeds {MAX_BYTES} input bytes")
    return data.decode("utf-8"), hashlib.sha256(data).hexdigest(), len(data)


def dependencies(directory, data):
    """Report unavailable direct inputs, but never walk or admit their graphs."""
    for index, (name, item) in enumerate(data.get("dependencies", {}).items()):
        if index == MAX_FILES:
            break
        if isinstance(item, str):
            item = {"path": item}
        try:
            path = manifest_path(dependency_path(directory, name, item))
            if not path.is_file():
                raise ValueError(f"{name}: missing dependency {path}")
        except (ValueError, KeyError, TypeError, OSError) as e:
            yield dict(name=name, status="blocked", message=str(e))
        else:
            yield dict(name=name, status="unchecked")


def project_sources(manifest, data, features, file, owner):
    directory = manifest.parent
    modules, sources, providers = source_selection(manifest, data, features)
    redirects = {(directory / a).resolve(): (directory / b).resolve() for a, b in providers.items()}
    target = (directory / file).resolve() if file else None
    found = False
    for spec in [dict(name="", sources=sources), *modules]:
        module = spec["name"]
        if owner and owner != module:
            continue
        interface = spec.get("interface")
        files = ([interface] if interface else []) + spec["sources"]
        for source in files:
            original = (directory / source).resolve()
            path = redirects.get(original, original)
            if target and target not in (original, path):
                continue
            if not original.is_relative_to(directory) or not path.is_relative_to(directory):
                raise ValueError(f"{source}: source lies outside package {directory}")
            found = True
            yield module, path, source == interface
    if target and not found:
        raise ValueError(f"{target}: not a selected manifest source; use --file without --project to read it alone")


def discover(args, compiler_path=None):
    """Filter by module before opening source files. Send only captured bytes to Lean."""
    result = dict(checked=False, scope="file-local", declarations=[], sources=[], diagnostics=[],
                  dependencies=[], incomplete=False, truncated=False)
    features = sorted(set(args.feature))
    budget = MAX_BYTES
    entry = args.name
    if args.project or not args.file:
        manifest = manifest_path(args.project or Path(".")).resolve(strict=True)
        if manifest.suffix == ".vpkg":
            raise ValueError("--declared needs source, not a packed package")
        text, digest, size = snapshot(manifest, budget)
        budget -= size
        data = tomllib.loads(text)
        check_language(manifest, data["package"])
        result["project"] = dict(manifest=str(manifest), sha256=digest, features=features)
        result["dependencies"] = list(dependencies(manifest.parent, data))
        result["truncated"] = len(data.get("dependencies", {})) > MAX_FILES
        owner, _, entry = entry.rpartition(".") if entry else ("", "", None)
        sources = project_sources(manifest, data, features, args.file, owner)
    else:
        sources = [("", args.file.resolve(), False)]

    blocked = any(d["status"] == "blocked" for d in result["dependencies"])
    ambiguous = False
    declarations = result["declarations"]
    diagnostics = result["diagnostics"]
    binary = compiler_binary(compiler_path)
    with tempfile.TemporaryDirectory(prefix="vive-declared-") as temp, package_compiler(binary) as compiler:
        work = Path(temp)
        output = work / "report"
        for index, (module, path, interface) in enumerate(sources):
            # A one-row named query still needs evidence of uniqueness.
            # Probe subsequent files in the same batch without lowering more bodies.
            remaining = args.limit - len(declarations)
            if index == MAX_FILES or (not remaining and (not args.name or ambiguous)):
                result["truncated"] = True
                break
            try:
                text, digest, size = snapshot(path, budget)
            except (OSError, ValueError) as e:
                diagnostics.append(dict(file=str(path), phase="source", message=str(e)))
                result["incomplete"] = blocked = True
                continue
            budget -= size
            request = dict(path=str(path), source=text, entry=entry,
                           limit=remaining, interfaceFile=interface)
            compiler("discover", write(work / "request", request), output)
            report = json.loads(output.read_bytes())
            result["sources"].append(dict(file=str(path), sha256=digest, module=module, blocked=report["blocked"],
                                          imports=report["imports"], incomplete=report["incomplete"]))
            for row in report["declarations"]:
                row["module"] = module
                row["declaration"]["sha256"] = digest
                declarations.append(row)
            if args.name and (len(declarations) > 1 or report["moreDeclarations"]):
                ambiguous = True
            diagnostics.extend(report["diagnostics"])
            result["incomplete"] |= report["incomplete"]
            result["truncated"] |= report["truncated"]
            blocked |= report["blocked"]
    if len(diagnostics) > MAX_DIAGNOSTICS:
        del diagnostics[MAX_DIAGNOSTICS:]
        result["truncated"] = True
    if blocked or (result["truncated"] and not ambiguous):
        result["status"] = "blocked"
    elif ambiguous:
        result["status"] = "ambiguous"
    elif args.name and not declarations:
        result["status"] = "not-found"
    else:
        result["status"] = "diagnostic" if diagnostics else "unchecked"
    return result


def main(args, compiler_path=None):
    parser = input_parser("vive show")
    parser.add_argument("name", nargs="?")
    parser.add_argument("--declared", action="store_true", required=True)
    parser.add_argument("--project", type=Path)
    parser.add_argument("--file", type=Path)
    parser.add_argument("--feature", action="append", default=[])
    parser.add_argument("--limit", type=int, default=32)
    parser.add_argument("--json", action="store_true")
    ns = parser.parse_args(args)
    if not 1 <= ns.limit <= 128:
        parser.error("--limit must be between 1 and 128")
    if ns.file and not ns.project and ns.feature:
        parser.error("--feature needs a project")
    try:
        report = discover(ns, compiler_path)
    except (ValueError, KeyError, TypeError, OSError) as e:
        print(f"vive show: {e}", file=sys.stderr)
        return 1
    print(json.dumps(report, ensure_ascii=False, indent=None if ns.json else 2))
    return int(bool(ns.name and not report["declarations"]))
