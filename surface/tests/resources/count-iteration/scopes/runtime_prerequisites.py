"""Pure recount of already-produced raw Leaf/typed transport receipts."""
from copy import deepcopy
from pathlib import Path
import signal
from types import SimpleNamespace

READER_GATE = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'
LEASE_GATE = '993cda54ee037bbaecbc3218a420cca9afa21a2e'
TRANSPORT_GATE = 'd9cefe1b98b08d908433bfe20e99a087be62404a'


def require(value, message):
    if not value:
        raise ValueError(message)


def restored(data, root):
    """Restore the old producer's recorded path basis, never current tool inodes."""
    import json
    out = root / data['artifacts_relative']
    require(out.is_absolute() and out.is_relative_to(root / '.local') and '..' not in out.parts,
            'unbound prerequisite output basis')
    return json.loads(json.dumps(data).replace('$VIVE_ROOT', str(root)).replace('$RUN_ROOT', str(out)))


def reader(data, positive, adapter, root):
    require(type(data) is dict, 'Reader prerequisite must be a report object')
    require(data.get('format') == 'count-resource-cost-adapter-qualification-1' and
        data.get('status') == 'passed-direct-raw-leaf-controls' and data.get('source_revision') == READER_GATE and
        data.get('failures') == [], 'Reader raw-leaf prerequisite absent')
    historical = dict(cc=data['commands'][0]['argv'][0], lake=data['commands'][1]['argv'][0])
    # Existing literal/argv/stream/source/Fault/retirement recount; no old process runs.
    positive.validate_adapter_receipt(data, historical, adapter, root)


def lease(data, module, latch, adapter, positive, cases, mapping, probe, lease_source, root):
    require(type(data) is dict, 'Lease prerequisite must be a report object')
    rt = positive.rt
    require(data.get('status') == module.PASSED and data.get('source_revision') == LEASE_GATE and
        data.get('actual_core_tools_built_from') == module.CORE and data.get('first_failure') is None and
        data.get('failures') == [] and data.get('remaining_outputs') == [], 'Lease raw-leaf prerequisite absent')
    old = restored(data, root); out = root / old['artifacts_relative']; scripted = []
    for profile in ('legacy', module.PROFILE):
        for case in cases:
            name = profile + '-' + case['id']; path = out / (name + '.vive')
            item = dict(label=name, path=path, profile=profile, case=case)
            if case['id'] == 'close-success1':
                item['fault'] = deepcopy(mapping['expected_Reference_template'])
                item['fault']['fault'] = item['fault']['fault'].replace('<scripted_source>', str(path))
            scripted.append(item)
    offered = SimpleNamespace(out=out, provider=out / 'lease-original.vive', cases=cases,
                              scripted=scripted, tools=old['tools'])
    plan = module.plan(offered, latch)
    require(len(old['commands']) == len(plan) == 69 and
        old['validated_stages'] == [s['label'] for s in plan] and len(old['alpha_commutations']) == 8,
        'incomplete declared Lease raw gate')
    lookup = {i['label']: i for i in scripted}
    files = {f['path']: f['text'] for f in old['files']}
    for spec, actual in zip(plan, old['commands']):
        require(actual['label'] == spec['label'] and actual['kind'] == spec['kind'] and
            actual['argv'] == spec['argv'] and actual['cwd'] == str(spec.get('cwd', root)) and
            actual['outcome'] == 'completed' and type(actual['returncode']) is int, 'Lease actor identity changed')
        kind = spec['kind']; item = lookup.get(spec.get('item'))
        if kind == 'profile-refusal':
            require(actual['returncode'] != 0 and not actual['stdout'] and
                'cost-close-payload-v1 requires only VIVE_OBSERVER_REPORT' in actual['stderr'], 'wrong raw profile refusal')
            continue
        require(actual['returncode'] == 0 and not actual['stderr'], 'Lease prerequisite process failed')
        if kind in ('native', 'Reference', 'fault'):
            expected = (next(c for c in cases if c['id'] == spec['case'])['expected_native'][spec['profile']]
                if kind == 'native' else spec['expected'] if kind == 'fault' else
                item['case']['expected_Reference'][item['profile']])
            rt.same(rt.decode(actual['stdout']), expected, 'Lease raw literal/exact Fault differs')
        elif kind == 'snapshot':
            value = rt.decode(actual['stdout']); path = spec['path']
            require(value['sources'] == [[path, files[path]]] and value['entry'] == path and value['version'] == 1,
                    'Lease raw snapshot lost exact source closure')
            module.checked_lease(value['interface'], not spec.get('original', False))
            if item:
                transform = adapter._legacy.transform_provider if item['profile'] == 'legacy' else adapter.transform_provider
                text = transform(lease_source, item['case']['provider'], **({'family': 'vloop'} if item['profile'] == 'legacy' else {}))
                positive.raw_leaf_projection(lease_source, text, adapter._legacy)
                require(files[path] == text + '\n' + probe, 'Lease raw source changed beyond frozen leaf/probe')
        elif kind == 'admit':
            require(actual['stdout'].startswith('checked '), 'Lease raw admission absent')
    require(len(old['observations']) == 34 and all(sum(o['backend'] == k for o in old['observations']) == n
        for k, n in [('native', 24), ('Reference', 8), ('fault', 2)]) and
        len(old['cleanup']) == 6 and all(c['removed'] and c['absent'] and not c['consumers'] for c in old['cleanup']),
        'Lease raw observations/retirements incomplete')


def transport(data, module, root):
    require(type(data) is dict, 'transport prerequisite must be a report object')
    require(data.get('source_revision') == TRANSPORT_GATE and data.get('status') == 'passed-typed-Result-observer-transport' and
        data.get('failures') == [] and data.get('Core_executed') is False and data.get('Source_executed') is False,
        'typed transport prerequisite absent')
    commands = {c['label']: c for c in data['commands']}
    require(len(commands) == len(data['commands']) == 55 and len(data['observations']) == 36 and
        len(data['refused_padding']) == 9 and len(data['cleanup']) == 9, 'incomplete typed transport gate')
    labels = {'cc-version'}
    for width in (1, 2, 3):
        for profile in module.MODES:
            prefix = str(width) + '-' + profile
            labels.add(prefix + '-build')
            built = commands[prefix + '-build']
            require(built['returncode'] == 0 and built['outcome'] == 'completed', 'transport build incomplete')
            for mode in (0, 1, 2, 3):
                name = prefix + '-mode-' + str(mode); labels.add(name); c = commands[name]
                require(c['outcome'] == 'completed' and type(c['returncode']) is int and
                    c['returncode'] == 0 and not c['stderr'], 'transport observation process failed')
                import json
                actual = json.loads(c['stdout'])
                require(actual == dict(ok=mode in (0, 3), calls=1, inputs=module.INPUTS[width], outputs=module.OUTPUTS[mode]),
                        'transport hid/order-changed real result places')
            for mode in {1: (4, 5), 2: (5,), 3: ()}[width]:
                name = prefix + '-padding-' + str(mode); labels.add(name); c = commands[name]
                require(c['outcome'] == 'completed' and c['returncode'] == -signal.SIGABRT and not c['stdout'] and
                    'invalid-padding-entered-callee' not in c['stderr'], 'transport invalid padding reached callee')
    require(set(commands) == labels and all(c['removed'] for c in data['cleanup']), 'transport coverage/retirement changed')
