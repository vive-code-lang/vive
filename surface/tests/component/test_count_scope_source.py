"""Counted reader and lease scopes through both exits of a consuming close."""
from collections import defaultdict
from importlib import import_module
import json
import re
import subprocess
import unittest

from surface.tests.component.test_count_resource_source import HERE, SOURCE
from surface.tests.fixtures import loop_cleanup as loop
from surface.tests.fixtures.packages import ROOT, workspace
from surface.tools.native_frontend import request

codec = import_module('surface.tests.resources.count-iteration.scopes.runtime_codecs')
adapters = import_module('surface.authoring.count-resource.adapters')
SCOPES = HERE / 'scopes'
OBSERVER = ROOT / 'surface/authoring/count-resource/observer.c'
ARCHIVE = (HERE / 'preserved/provider.vive').read_text()


def action(row):
    if row['provider_kind'] == 'lease':
        return 'Pulse(Count(a),Choice(b))'
    if row['entry'] == 'run' and row['template'].startswith('additions/'):
        return 'Ticks(Count(a))'
    return {
        'policy': 'Policy(Choice(a))',
        'run': 'Read(Count(a),Mode(b),Byte(c))',
        'via_worker': 'ViaWorker(Count(a),Mode(b),Byte(c))',
        'early': 'Early(Count(a),Mode(b),Byte(c))',
        'after_close': 'AfterClose(Count(a),Byte(b))',
        'shadow': 'Shadow(Count(a))',
        'nested': 'Nested(Count(a))',
        'assign': 'Assign(Count(a))',
        'capture': 'Capture(Count(a))',
        'endpoint': 'Endpoint(Byte(a))',
    }[row['entry']]


def lease(text):
    """Exercise the distinct Lease identity with the same underlying file operations."""
    return (text.replace('Reader', 'Lease').replace('open_reader', 'acquire_lease')
            .replace('read_reader', 'pulse_lease').replace('close_reader', 'release_lease'))


def replay(test, work, source, selection, policy, rows):
    adapt = lease if rows[0]['provider_kind'] == 'lease' else str
    (work / 'reader.vive').write_text(adapt(SOURCE))
    provider = work / 'provider.vive'
    provider.write_text(adapt((loop.HERE / provider.name).read_text()))
    path = work / 'scope.vive'
    path.write_text(adapt(source) + f'''
pub fn observe(a b c:word) -> tag payload spare:word
  reply := run(Action.{selection},{'true' if policy == 'replace' else 'false'})?
  match reply
    Ok(value) => return 0,word(value),0
    Err(code) => return 1,word(code),0
''')
    binary = loop.compile_observer(work, path, provider, OBSERVER, '-DVIVE_OBSERVER_REPORT')
    for row in rows:
        with test.subTest(policy=policy, case=row['id']):
            args = codec.native_arguments(row)
            actual = json.loads(subprocess.check_output([binary, *map(str, args)]))
            test.assertEqual(actual, codec.native_literal(row, policy))
            model = adapters.transform_provider(ARCHIVE, row['provider'])
            model = re.sub(r'^(resource |proc )', r'pub \1', model, flags=re.M)
            provider.write_text(adapt(model.replace('private proc ', 'proc ')))
            ref = request('run', path=path, entry='observe', inputs=args[:3])['observation']
            expected = codec.reference_literal(row, policy)
            test.assertEqual(ref, dict(status='ok' if expected['ok'] else 'err',
                                       result=[*expected['words'], 0] if expected['ok'] else None))


class CountScopeSource(unittest.TestCase):
    def test_selected_status_and_exact_file_custody(self):
        source = (SCOPES / 'current.vive').read_text().replace('../../failure-scope/loops/', '')
        source = source.replace('../current.vive', 'reader.vive')
        groups = defaultdict(list)
        original, extra = (json.loads((SCOPES / f).read_text()) for f in ('matrix.json', 'additions/matrix.json'))
        for row in codec.rows(original, extra):
            groups[action(row)].append(row)
        with workspace() as work:
            for selection, rows in groups.items():
                for policy in ('keep', 'replace'):
                    replay(self, work, source, selection, policy, rows)
