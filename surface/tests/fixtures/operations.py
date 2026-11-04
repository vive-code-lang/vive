"""Checked provider fixtures shared by operation tests."""
from copy import deepcopy
import json
from pathlib import Path

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_source import probe

ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / "surface/tests/operations/settlement/nested/source"
NESTED = SOURCE / "integration"
COMPOSITION = ROOT / "surface/tests/operations/composition"


class NestedOperations:
    def __init__(self):
        self.corpus = json.loads((NESTED / 'cases.json').read_text())
        self.source = (NESTED / self.corpus['source']).read_text()
        self.legacy = json.loads((COMPOSITION / 'continuation-source.json').read_text())
        record = json.loads((ROOT / 'docs/spec/results/surface-operation-continuation-probe.json').read_text())
        self.interface = json.loads(next(c['stdout'] for c in record['commands'] if c['label'] == 'baseline-body-query'))
        # Structural neighbor only; the native receiver queries the actual helper.
        root = deepcopy(next(p for p in self.interface['procedures'] if p['name'] == 'close_ready')['formals'][0])
        self.interface['procedures'].append(dict(name='fixture_choice', params=[], keyParams=[], orderParams=[], formals=[root]))

    def library(self, metadata=None):
        return CoreLibrary(ROOT / self.corpus['provider'], self.interface if metadata is None else metadata)

    def unit(self, source=None, metadata=None):
        return probe(self.source if source is None else source, self.library(metadata),
                     source_name='client.vive', result_mode='scoped-row')


class ScopedOperations:
    def __init__(self):
        self.corpus = json.loads((SOURCE / 'scoped/cases.json').read_text())
        report = json.loads((ROOT / 'docs/spec/results/surface-nested-operation-generation.json').read_text())
        self.interface = json.loads(next(c['stdout'] for c in report['commands'] if c['label'] == 'baseline-provider-query'))

    def library(self, interface=None):
        interface = deepcopy(self.interface) if interface is None else interface
        close = next(p for p in interface['procedures'] if p['name'] == 'close_ready')
        for name in ('fixture_choice','finish'):
            choice = deepcopy(close)
            choice['name'] = name
            choice['formals'] = [f for f in choice['formals'] if f['name'] == 'slot']
            interface['procedures'].append(choice)
        settled = deepcopy(next(f for p in interface['procedures'] if p['name'] == 'late_ack'
                                for f in p['formals'] if f['name'] == 'done'))
        settled.update(entry=True, ok=True, err=True, name='first')
        pair = deepcopy(close)
        pair['name'] = 'fixture_pair'
        pair['formals'] = [deepcopy(close['formals'][0]), settled, {**settled, 'name': 'second'}]
        interface['procedures'].append(pair)
        return CoreLibrary(ROOT / 'core/bench/resource/owned-read/protocol.vive', interface)
