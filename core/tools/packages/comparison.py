"""Compare checked public procedures and their callers in two package trees."""
from collections import defaultdict
from dataclasses import dataclass, replace
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from .build import compiler_binary
from .cleanup import CleanupCalls
from .compiler import package_compiler
from .manifest import encode, public_names
from .bindings import Workers
from .layouts import WorkerLayouts
from .review import checked_package, checked_steps, review_roots, verify


@dataclass
class Snapshot:
    package: str
    contracts: dict
    providers: dict
    exports: dict
    effects: dict
    nodes: dict
    cleanup: CleanupCalls
    workers: dict
    inputs: dict
    receipts: list
    direct_calls: dict | None
    steps: dict | None = None

    def verify(self):
        verify(self.package, self.inputs, self.receipts)


def _direct_calls(body, bindings):
    """Pair the formal names with their actuals, retaining the physical slot view."""
    for site in bindings.calls(body):
        arguments = site['arguments']
        slots = [arg['slot'] for arg in arguments]
        inputs = body['decl']['args']
        places = [inputs[i]['name'] if i < len(inputs) else None for i in slots]
        yield dict(site, slots=slots, places=places)


def _dispatch_rows(project, nodes):
    """Keep checked selectors paired with their implementations, including private ones."""
    rows = defaultdict(set)
    for pkg in project.packages:
        for name, bindings in project.images.header(pkg)['methods']:
            if name not in nodes:
                continue
            # Core checks agreement on shared keys. Contributions can repeat
            # across archives, and their order does not select an implementation.
            table = rows[name]
            table.add(encode(('default', bindings['hasDefault'])))
            for kind in ('targets', 'receivers', 'families'):
                table.update(encode((kind, key, target)) for key, target in bindings.get(kind, ()))
    return rows


def snapshot(root, features, binary, compiler, work, *, explain_calls=False, explain_steps=False, reviewer=None):
    with checked_package(root, features, binary, compiler, work) as (session, project, inputs, receipts):
        packages = project.packages
        package = packages[-1]
        images = project.images
        contracts = session.contract(packages, images, None)
        roots, principals = review_roots(project)
        names = public_names(package.identity, images.header(package).get('logical', {}), 'core')
        # Effects and call edges use the checked worker, even for an aliased slice.
        exports = {label: principals.get(name, name) for label, name in names}
        reader = replace(session, compiler=reviewer) if reviewer else session
        cleanup = CleanupCalls(project, roots, reader.query)
        nodes = images.call_nodes(packages, project.call_index, roots | cleanup.direct.keys())
        layouts = WorkerLayouts(project, nodes)
        dispatch = _dispatch_rows(project, nodes)
        workers, effects = {}, {}
        bindings = Workers(project) if explain_calls else None
        direct_calls = {} if explain_calls else None
        steps = {} if explain_steps else None
        for pkg in packages:
            for member, key in images.members(pkg, names=nodes):
                name = member['signature']['name']
                # Core checks shared declarations for agreement. An opaque
                # reexport must not replace a digest that includes the body.
                if not key and name in workers:
                    continue
                effects[name] = member['effects']
                digest = hashlib.sha256(encode(member).encode())
                if rows := dispatch.get(name):
                    for row in sorted(rows):
                        digest.update(row.encode())
                checked = None
                if key:
                    body = images.encoded_body(key)
                    digest.update(body.encode())
                    if explain_calls or explain_steps or layouts.needs_body(body):
                        checked = json.loads(body)
                    if explain_steps:
                        steps[name] = checked_steps(checked)
                    if explain_calls:
                        calls = list(_direct_calls(checked, bindings))
                        if calls:
                            direct_calls[name] = calls
                layouts.update(digest, member, checked)
                workers[name] = digest.digest()
        providers = {p.identity: p.providers for p in packages if p.providers}
        return Snapshot(package.identity, contracts, providers, exports, effects, nodes, cleanup, workers, inputs,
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
        for field in ('inputs', 'success', 'refusal', 'unwind', 'forgets', 'occupied'):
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

    # A changed helper can reach a disposer through ordinary calls. Propagate
    # from there only through applications that selected that disposer.
    if before.cleanup.direct or after.cleanup.direct:
        reached = changed | callers
        for side in (before, after):
            callers.update(side.cleanup.affected(reached))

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
