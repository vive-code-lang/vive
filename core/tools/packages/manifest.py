"""Resolve local packages, explicit feature choices and provider bindings."""
from dataclasses import dataclass, field
from functools import cached_property
import json
import os

import distribution
from pathlib import Path
import subprocess
import tomllib

STDLIB = Path(__file__).resolve().parents[2] / "std" / "vive.toml"


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def manifest_path(path):
    return (path / "vive.toml" if path.is_dir() else path).resolve(strict=True)


@dataclass
class Package:
    path: Path
    name: str
    version: str
    features: tuple
    sources: list
    providers: dict
    dependencies: list
    exports: dict
    trusted: list
    binary: bool = False
    modules: list = field(default_factory=list)
    binaries: dict = field(default_factory=dict)
    tests: dict = field(default_factory=dict)
    contract: str | None = None
    call_sites: list = field(default_factory=list)
    inline: list = field(default_factory=list)
    local: list = field(default_factory=list)
    separate: list = field(default_factory=list)
    split_headers: bool = False

    @property
    def identity(self):
        return f"{self.name}@{self.version}"

    @cached_property
    def key(self):
        return encode([str(self.path), self.identity, self.features, self.providers])


def resolve(root, requested):
    ordered, by_path, identities = [], {}, {}

    active = set()
    standard_modules = set()

    def load(path, features):
        path = manifest_path(path)
        if path in active:
            raise ValueError("package dependency cycle through " + str(path))
        binary = path.suffix == ".vpkg"
        if binary:
            info = distribution.metadata(path)
            if features and sorted(features) != sorted(info["features"]):
                raise ValueError(f"{path} was built with features {info['features']}")
            features = info["features"]
            data = {"package": {"name": info["name"], "version": info["version"], "sources": []}}
        choices = tuple(sorted(set(features)))
        if path in by_path:
            previous = by_path[path]
            if previous.features != choices:
                raise ValueError(f"{path} selected with conflicting features {previous.features} and {choices}")
            return previous, None
        if not binary:
            data = tomllib.loads(path.read_text())
        decl = data["package"]
        modules = data.get("module", [])
        sources = list(decl.get("sources", [] if modules else ["lib.vive"]))
        providers = dict(data.get("providers", {}))
        for feature in (() if binary else choices):
            if feature not in data.get("features", {}):
                raise ValueError(f"{path} has no feature {feature!r}")
            configuration = data["features"][feature]
            sources.extend(configuration.get("sources", []))
            providers.update(configuration.get("providers", {}))
        native = data.get("native", {})
        pkg = Package(path, decl["name"], decl["version"], choices, sources, providers, [],
                      data.get("exports", {}), native.get("trust", []), binary, modules,
                      data.get("bin", {}), data.get("test", {}), decl.get("contract"),
                      call_sites=native.get("call_sites", []),
                      inline=native.get("inline", []), local=native.get("local", []),
                      separate=native.get("separate", []),
                      split_headers=native.get("split_headers", False))
        active.add(path)
        return pkg, iter(sorted(data.get("dependencies", {}).items()))

    first, edges = load(root, requested)
    stack = [(first, edges, None)]
    while stack:
        pkg, edges, incoming = stack[-1]
        child = next(edges, None) if edges is not None else None
        if child is not None:
            name, item = child
            item = {"path": item} if isinstance(item, str) else item
            if name == "std" and "modules" in item:
                standard_modules.update(item["modules"])
                item = {**item, "path": STDLIB}
            dep, more = load(pkg.path.parent / (item.get("artifact") or item["path"]), item.get("features", []))
            stack.append((dep, more, (name, item)))
            continue
        stack.pop()
        if edges is not None:
            active.remove(pkg.path)
            if pkg.identity in identities:
                raise ValueError(f"{pkg.identity} resolves to both {identities[pkg.identity]} and {pkg.path}")
            identities[pkg.identity] = pkg.path
            by_path[pkg.path] = pkg
            ordered.append(pkg)
        if incoming is not None:
            parent = stack[-1][0]
            name, item = incoming
            if pkg.name != name or ("version" in item and pkg.version != item["version"]):
                raise ValueError(f"{parent.path} expects {name} {item.get('version', '')}, found {pkg.identity}")
            if "revision" in item and revision(pkg) != item["revision"]:
                raise ValueError(f"{pkg.identity} does not match the pinned Git revision {item['revision']}")
            parent.dependencies.append(pkg)
    if STDLIB in by_path and by_path[STDLIB] is not first:
        std = by_path[STDLIB]
        logical = {m["name"].removeprefix("std."): m for m in std.modules}
        std.modules = []
        for name in sorted(standard_modules):
            if name in logical:
                std.modules.append(logical[name])
                continue
            if not name.isidentifier() or not (STDLIB.parent / (name + ".vive")).is_file():
                raise ValueError(f"unknown standard module {name!r}")
            std.sources.append(name + ".vive")
        std.features = tuple(sorted(standard_modules))
    return ordered


def closure(pkg):
    seen, deps = set(), []
    pending = [(d, False) for d in reversed(pkg.dependencies)]
    while pending:
        node, leaving = pending.pop()
        if leaving:
            deps.append(node)
        elif node.key not in seen:
            seen.add(node.key)
            pending.append((node, True))
            pending.extend((child, False) for child in reversed(node.dependencies))
    return deps


def revision(pkg):
    if pkg.binary:
        return distribution.metadata(pkg.path)["revision"]
    result = subprocess.run(["git", "-C", str(pkg.path.parent), "rev-parse", "--verify", "HEAD"],
                            text=True, capture_output=True)
    return result.stdout.strip() if result.returncode == 0 else None


def lock(packages):
    root = packages[-1].path.parent
    rows = []
    for pkg in packages:
        rows.append(dict(package=pkg.identity, path=os.path.relpath(pkg.path, root),
                         revision=revision(pkg),
                         features=pkg.features, providers=pkg.providers,
                         dependencies=[d.identity for d in pkg.dependencies]))
    return json.loads(encode(rows))
