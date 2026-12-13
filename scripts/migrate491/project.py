"""Resolve package sources, including selected dependencies, with the draft tools."""
import json
from pathlib import Path
import subprocess
import sys


def plan(draft, root, features):
    # The two editions' Python modules have the same names. Keep their imports separate.
    args = [sys.executable, "-I", __file__, draft, root, *features]
    p = subprocess.run(args, text=True, capture_output=True)
    if p.returncode:
        raise ValueError(p.stderr.strip())
    return json.loads(p.stdout)


def requests(draft, root, features):
    sys.path.insert(0, str(draft / "core"))
    from tools.packages.manifest import closure, resolve

    for package in resolve(root, features):
        if package.binary:
            raise ValueError(f"migrate {package.path} from source and repack it")
        deps = [p.identity for p in closure(package)]
        yield dict(package.source_request(), imports=deps, manifest=str(package.path),
                   features=package.features)


def observe_project(path: Path, draft: Path, features=()):
    from .draft import Draft, _run, collect, locate_site

    draft = draft.resolve()
    inputs = plan(draft, path.resolve(), features)
    roots = {r["identity"]: Path(r["directory"]) for r in inputs}
    local = [r for r in inputs if not roots[r["identity"]].is_relative_to(draft)]
    manifests = [Path(r["manifest"]) for r in local]
    reports, events = _run(draft, "observe491", "--packages", request=json.dumps(inputs))

    def locate(label, home=None):
        package, _, rest = label.partition("/")
        if package in roots:
            return str(roots[package] / rest)
        return str(home / label) if home else label

    sources = {}
    for package, report in zip(local, reports, strict=True):
        root = Path(package["directory"])
        modules = {}
        for unit in package["logicalModules"]:
            for file in unit.get("core", []) + unit.get("surface", []):
                modules[(root / file).resolve()] = unit["name"] + "."
        files = report.pop("files")
        report["spawn"] = list(map(locate, report["spawn"]))
        for name, info in files.items():
            for proc in info["procedures"]:
                proc["location"] = locate(proc["location"])
                proc["origin"] = locate(proc["origin"])
                for op in proc["body"]:
                    op["location"] = locate(op["location"])
            for origin in info["bindings"]["origins"]:
                origin[1] = locate(origin[1])
            for sig in info["signatures"]:
                site = sig["declaration"]
                site["file"] = locate(site["file"])
            file = Path(name)
            src = sources[file] = Draft(file, draft, {**report, **info})
            src.manifest = Path(package["manifest"])
            src.features = package["features"]
            src.module_prefix = modules.get(file, "")

    # Relative filenames in a mixed module refer to the active package's root.
    traces = []
    for name, site, payload in events:
        if name == "package":
            home = Path(site)
            continue
        if home.is_relative_to(draft):
            continue
        site = locate_site(site, lambda label: locate(label, home))
        traces.append((name, site, payload))
    collect(sources, traces)
    return manifests, sources


if __name__ == "__main__":
    try:
        print(json.dumps(list(requests(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3:]))))
    except (OSError, ValueError) as err:
        sys.exit(str(err))
