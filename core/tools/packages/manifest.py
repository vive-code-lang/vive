"""Resolve local packages, explicit feature choices and provider bindings."""
from dataclasses import dataclass
from functools import cached_property
import json
import os

import distribution
from pathlib import Path
import subprocess
import tomllib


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

    @property
    def identity(self):
        return f"{self.name}@{self.version}"

    @cached_property
    def key(self):
        return encode([str(self.path), self.identity, self.features, self.providers])


def resolve(root, requested):
    ordered, by_path, identities = [], {}, {}

    def visit(path, features, ancestors):
        path = manifest_path(path)
        if path in ancestors:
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
            return previous
        if not binary:
            data = tomllib.loads(path.read_text())
        decl = data["package"]
        sources = list(decl.get("sources", ["lib.vive"]))
        providers = dict(data.get("providers", {}))
        for feature in (() if binary else choices):
            if feature not in data.get("features", {}):
                raise ValueError(f"{path} has no feature {feature!r}")
            configuration = data["features"][feature]
            sources.extend(configuration.get("sources", []))
            providers.update(configuration.get("providers", {}))
        deps = []
        for name, item in sorted(data.get("dependencies", {}).items()):
            item = {"path": item} if isinstance(item, str) else item
            dep = visit(path.parent / (item.get("artifact") or item["path"]), item.get("features", []), (*ancestors, path))
            if dep.name != name or ("version" in item and dep.version != item["version"]):
                raise ValueError(f"{path} expects {name} {item.get('version', '')}, found {dep.identity}")
            if "revision" in item and revision(dep) != item["revision"]:
                raise ValueError(f"{dep.identity} does not match the pinned Git revision {item['revision']}")
            deps.append(dep)
        pkg = Package(path, decl["name"], decl["version"], choices, sources, providers, deps,
                      data.get("exports", {}), data.get("native", {}).get("trust", []), binary)
        if pkg.identity in identities:
            raise ValueError(f"{pkg.identity} resolves to both {identities[pkg.identity]} and {path}")
        identities[pkg.identity] = path
        by_path[path] = pkg
        ordered.append(pkg)
        return pkg

    visit(root, requested, ())
    return ordered


def closure(pkg):
    seen, deps = set(), []
    def visit(node):
        if node.key in seen:
            return
        seen.add(node.key)
        for child in node.dependencies:
            visit(child)
        deps.append(node)
    for child in pkg.dependencies:
        visit(child)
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
