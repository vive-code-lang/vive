"""Resolve the same manifest graph as a build for one editor session."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import distribution
from manifest import closure, resolve


def describe(package):
    request = dict(identity=package.identity, directory=str(package.path.parent),
                   sources=package.sources, templates=package.templates, logicalModules=package.modules, contract=package.contract,
                   dataSymbols=package.data_symbols,
                   providers=sorted(package.providers.items()), imports=[])
    archive = distribution.read(package.path)[1] if package.binary else None
    return dict(request=request, dependencies=[p.identity for p in closure(package)],
                archive=archive)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("project", type=Path)
    parser.add_argument("--feature", action="append", default=[])
    args = parser.parse_args()
    print(json.dumps([describe(p) for p in resolve(args.project, args.feature)]))
