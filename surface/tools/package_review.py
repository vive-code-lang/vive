"""Compare checked public procedures and their callers in two package trees."""
import argparse
from collections import defaultdict
from contextlib import closing
from dataclasses import dataclass
import hashlib
import json
from itertools import chain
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
    direct_calls: dict | None
    steps: dict | None = None

    def verify(self):
        if not files_current(self.inputs) or any(not sources_current(pkg, row) for pkg, row in self.receipts):
            raise ValueError(f'stale package inputs: {self.package}; rerun the review')


def _direct_calls(body, nodes):
    """Preserve physical argument positions, including compiler temporaries."""
    args = body['decl']['args']
    for pc, instruction in enumerate(body['code']):
        step = instruction.get('step')
        if not step or 'call' not in step['op']:
            continue
        call = step['op']['call']
        target = nodes.get(call['name'])
        callee = call['name']
        if target:
            callee = target['origin'] + '::' + (target['sourceName'] or callee)
        places = [args[i]['name'] if i < len(args) else None for i in call['args']]
        yield dict(pc=pc, callee=callee, slots=call['args'], places=places, windows=call['windows'],
                   types=call['types'], success=step['yes'], refusal=step['no'])


def _checked_steps(body):
    """Keep physical slot order and executable operations, not source locations."""
    decl = body['decl']
    slots = [{key: arg[key] for key in ('name', 'ty', 'live', 'binding', 'loanFrom', 'otherOrigins')
              if key in arg} for arg in chain(decl['args'], decl['locals'])]
    return dict(slots=slots, inputs=len(decl['args']), success=decl['yes'], refusal=decl['no'],
                code=body['code'])


def snapshot(root, features, binary, compiler, work, *, explain_calls=False, explain_steps=False):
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
        direct_calls = {} if explain_calls else None
        steps = {} if explain_steps else None
        for pkg in packages:
            for member, key in images.members(pkg, names=nodes):
                name = member['signature']['name']
                effects[name] = member['effects']
                digest = hashlib.sha256(encode(member).encode())
                if key:
                    body = images.encoded_body(key)
                    digest.update(body.encode())
                    if explain_calls or explain_steps:
                        checked = json.loads(body)
                    if explain_steps:
                        steps[name] = _checked_steps(checked)
                    if explain_calls:
                        calls = list(_direct_calls(checked, nodes))
                        if calls:
                            direct_calls[name] = calls
                workers[name] = digest.digest()
        providers = {p.identity: p.providers for p in packages if p.providers}
        receipts = [(packages[i], row) for i, row in project.receipts]
        return Snapshot(package.identity, contracts, providers, exports, effects, nodes, workers, inputs,
                        receipts, direct_calls, steps)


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


def _step_changes(old, new):
    """Align by physical index, never by a heuristic source correspondence."""
    for name, delta in differences(old, new):
        left = delta.get('before', {})
        right = delta.get('after', {})
        change = {}
        for field in ('inputs', 'success', 'refusal'):
            if left.get(field) != right.get(field):
                change[field] = dict(before=left.get(field), after=right.get(field))
        for field, index in (('slots', 'slot'), ('code', 'pc')):
            a, b = left.get(field, ()), right.get(field, ())
            rows = []
            for i in range(max(len(a), len(b))):
                if i < len(a) and i < len(b) and a[i] == b[i]:
                    continue
                row = {index: i}
                if i < len(a):
                    row['before'] = a[i]
                if i < len(b):
                    row['after'] = b[i]
                rows.append(row)
            if rows:
                change[field] = rows
        yield name, change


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

    report = dict(package=before.package, changed_contracts=contracts,
                  changed_effects=dict(effect_changes(before, after)),
                  changed_providers=dict(differences(before.providers, after.providers)),
                  changed_workers=describe(changed), affected_callers=describe(callers),
                  proofs='not-run', native='not-run')
    if before.direct_calls is not None and after.direct_calls is not None:
        report['changed_direct_calls'] = [
            dict(worker=name, callers=describe([name]), **delta)
            for name, delta in differences(before.direct_calls, after.direct_calls)]
    if before.steps is not None and after.steps is not None:
        report['changed_steps'] = [
            dict(worker=name, callers=describe([name]), **delta)
            for name, delta in _step_changes(before.steps, after.steps)]
    return report


def review(old, new, features=(), *, explain_calls=False, explain_steps=False):
    binary = compiler_binary()
    with package_compiler(binary) as compiler, TemporaryDirectory(prefix='vive-review-') as tmp:
        before = snapshot(old, features, binary, compiler, Path(tmp),
                          explain_calls=explain_calls, explain_steps=explain_steps)
        after = snapshot(new, features, binary, compiler, Path(tmp),
                         explain_calls=explain_calls, explain_steps=explain_steps)
        result = compare(before, after)
        before.verify()
        after.verify()
        return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('old', type=Path)
    parser.add_argument('new', type=Path)
    parser.add_argument('--feature', action='append', default=[])
    parser.add_argument('--explain-calls', action='store_true', help='compare checked direct call slots and exits')
    parser.add_argument('--explain-steps', action='store_true', help='compare checked slots, exits and instructions')
    parser.add_argument('--check-contracts', action='store_true', help='exit 1 on public contract changes')
    args = parser.parse_args(argv)
    try:
        report = review(args.old, args.new, args.feature, explain_calls=args.explain_calls,
                        explain_steps=args.explain_steps)
    except (ValueError, OSError, KeyError) as error:
        print(json.dumps(dict(status='rejected', message=str(error))), file=sys.stderr)
        return 2
    print(encode(report))
    return int(args.check_contracts and bool(report['changed_contracts']))


if __name__ == '__main__':
    sys.exit(main())
