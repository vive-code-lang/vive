"""Compare checked public procedures and their callers in two package trees."""
import argparse
from collections import defaultdict
from contextlib import closing
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys
import time
from tempfile import TemporaryDirectory

from core.tools.packages.admission import sources_current
from core.tools.packages.build import Session, compiler_binary, declaration_query
from core.tools.packages.cache import Store, file_stamps, files_current, stamp
from core.tools.packages.compiler import package_compiler
from core.tools.packages.manifest import encode, public_names, resolve


@dataclass
class Snapshot:
    package: str
    contracts: dict
    providers: dict
    exports: dict
    effects: dict
    nodes: dict
    workers: dict
    inputs: dict
    receipts: list

    def verify(self):
        if not files_current(self.inputs) or any(not sources_current(pkg, row) for pkg, row in self.receipts):
            raise ValueError(f'stale package inputs: {self.package}; rerun the review')


def snapshot(root, features, binary, compiler, work):
    started = time.time_ns()
    packages = resolve(root, features)
    inputs = file_stamps(path for pkg in packages for path in pkg.manifest_inputs)
    for pkg in packages:
        if pkg.contract:
            inputs.update(file_stamps([pkg.path.parent / pkg.contract]))
    # Do not mix a manifest read before a replacement with its new stamp.
    if any(info[-1] > started for info in inputs.values()):
        raise ValueError(f'stale package selection: {root}')
    package = packages[-1]
    with closing(Store(work, package.path, binary)) as store:
        session = Session(store, work, compiler, [str(binary), stamp(binary)], None, defaultdict(list))
        project = session.admit(packages, located=False)
        images = project.images
        request = declaration_query(packages, images, None, contract=True)
        contracts = session.query('contract', request)
        exports = dict(public_names(package.identity, request['logical'], 'core'))
        nodes = images.call_graph(packages, None)['nodes']
        workers, effects = {}, {}
        for pkg in packages:
            for member, key in images.members(pkg, names=nodes):
                name = member['signature']['name']
                effects[name] = member['effects']
                digest = hashlib.sha256(encode(member).encode())
                if key:
                    digest.update(images.encoded_body(key).encode())
                workers[name] = digest.digest()
        providers = {p.identity: p.providers for p in packages if p.providers}
        receipts = [(packages[i], row) for i, row in project.receipts]
        return Snapshot(package.identity, contracts, providers, exports, effects, nodes, workers, inputs, receipts)


def differences(old, new):
    for field in sorted(old.keys() | new.keys()):
        if field not in old:
            yield field, {'after': new[field]}
        elif field not in new:
            yield field, {'before': old[field]}
        elif old[field] != new[field]:
            yield field, {'before': old[field], 'after': new[field]}


def contract_changes(old, new):
    for name, change in differences(old, new):
        if name not in old or name not in new:
            yield name, change
            continue
        fields = dict(differences(old[name], new[name]))
        if 'frame' in fields and 'frame' in old[name] and 'frame' in new[name]:
            fields.pop('frame')
            for field, delta in differences(old[name]['frame'], new[name]['frame']):
                fields['frame.' + field] = delta
        yield name, fields


def effect_changes(before, after):
    # Keep exit absence (null) distinct from a summary with no observed effects.
    for name in sorted(before.exports.keys() | after.exports.keys()):
        old = before.effects.get(before.exports.get(name))
        new = after.effects.get(after.exports.get(name))
        if old == new:
            continue
        if old is None or new is None:
            yield name, dict(before=old, after=new)
            continue
        fields = dict(differences(old, new))
        for phase in ('during', 'success', 'refusal'):
            if phase in fields and old.get(phase) is not None and new.get(phase) is not None:
                fields[phase] = dict(differences(old[phase], new[phase]))
        yield name, fields


def compare(before, after):
    if before.package != after.package:
        raise ValueError('compare the same package name and version')
    contracts = dict(contract_changes(before.contracts, after.contracts))
    changed = {name for name, _ in differences(before.workers, after.workers)}
    reverse = defaultdict(set)
    labels = defaultdict(set)
    for side in (before, after):
        for name, node in side.nodes.items():
            labels[name].add(node['origin'] + '::' + (node['sourceName'] or name))
            for callee in node['calls'] + node['targets']:
                reverse[callee].add(name)
        changed.update(side.exports[n] for n in contracts if n in side.exports)
    callers = set()
    pending = list(changed)
    while pending:
        for caller in reverse.get(pending.pop(), ()):
            if caller not in callers:
                callers.add(caller)
                if caller not in changed:
                    pending.append(caller)

    def describe(names):
        return sorted({label for name in names for label in labels.get(name, (name,))})

    return dict(package=before.package, changed_contracts=contracts,
                changed_effects=dict(effect_changes(before, after)),
                changed_providers=dict(differences(before.providers, after.providers)),
                changed_workers=describe(changed), affected_callers=describe(callers),
                proofs='not-run', native='not-run')


def review(old, new, features=()):
    binary = compiler_binary()
    with package_compiler(binary) as compiler, TemporaryDirectory(prefix='vive-review-') as tmp:
        before = snapshot(old, features, binary, compiler, Path(tmp))
        after = snapshot(new, features, binary, compiler, Path(tmp))
        result = compare(before, after)
        before.verify()
        after.verify()
        return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('old', type=Path)
    parser.add_argument('new', type=Path)
    parser.add_argument('--feature', action='append', default=[])
    parser.add_argument('--check-contracts', action='store_true', help='exit 1 on public contract changes')
    args = parser.parse_args(argv)
    try:
        report = review(args.old, args.new, args.feature)
    except (ValueError, OSError, KeyError) as error:
        print(json.dumps(dict(status='rejected', message=str(error))), file=sys.stderr)
        return 2
    print(encode(report))
    return int(args.check_contracts and bool(report['changed_contracts']))


if __name__ == '__main__':
    sys.exit(main())
