"""Internal Source-only origins against the frozen manual packet.

Matched retained Reader declaration metadata is not a live provider/Core check.
Every subprocess/projection query is denied; emitted Core/maps are compared as
complete products, without running Core, C, a target or a captured tool.
"""
from copy import deepcopy
import builtins
import gzip
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import _Parsed, _Parser, check_parsed, probe, walk
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import Graph, load
from surface.compiler.scope_origins import Ledger
from surface.compiler.shared import emit_shared

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/context/scope-origins'
ORACLE = json.loads((PACKET / 'oracle.json').read_text())


class _SourceFixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        receipt = json.loads(gzip.decompress((ROOT /
            'docs/research/results/surface-count-resource/prerequisites.json.gz').read_bytes()))
        cls.reader = json.loads(next(row['stdout'] for row in receipt['commands']
            if row['label'] == 'legacy-provider-snapshot'))['interface']

    def setUp(self):
        for name in ('subprocess.Popen', 'surface.compiler.core_interface.read_projection'):
            guard = patch(name, side_effect=AssertionError('Source-only test launched a process/provider'))
            guard.start()
            self.addCleanup(guard.stop)

    def library(self):
        return CoreLibrary(ROOT / 'surface/tests/pattern-in-scope/provider.vive', deepcopy(self.reader))

    def source(self, fixture='before'):
        return (PACKET / ORACLE['fixtures'][fixture]['source_file']).read_text()

    def checked(self, fixture='before', *, trace=True, engine='probe', source=None):
        row = ORACLE['fixtures'][fixture]
        source = self.source(fixture) if source is None else source
        if engine == 'probe':
            return probe(source, self.library(), source_name=row['file'], trace_authored_origins=trace)
        if engine == 'check_parsed':
            parser = _Parser(source, source_name=row['file'])
            module, domains, functions = parser.parse()
            return check_parsed(source, self.library(), _Parsed(parser, module, domains, functions),
                                tokens=parser.tokens, trace_authored_origins=trace)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / row['file']
            path.write_text(source)
            if engine == 'graph':
                graph = Graph(path, trace_authored_origins=trace)
                entry = graph.read(graph.entry, parser_token())
                return graph.check(entry, self.library())
            return load(path, self.library(), trace_authored_origins=trace)

    def json_equal(self, left, right):
        self.assertEqual(json.dumps(left, sort_keys=True), json.dumps(right, sort_keys=True))


class ScopeOriginProducer(_SourceFixture):
    def test_all_four_sources_admit_with_complete_products_unchanged(self):
        # Includes the two previously admission-unrun additive sources. Source
        # admission here does not qualify their provider/native behavior.
        for fixture in ORACLE['fixtures']:
            for engine in ('probe', 'load', 'graph', 'check_parsed'):
                with self.subTest(fixture=fixture, engine=engine):
                    ordinary = self.checked(fixture, trace=False, engine=engine)
                    traced = self.checked(fixture, trace=True, engine=engine)
                    self.assertIs(traced._ownership_validated, True)
                    self.assertIsInstance(traced._scope_origin_ledger, Ledger)
                    self.assertFalse(hasattr(ordinary, '_scope_origin_ledger'))
                    self.json_equal(ordinary.api(), traced.api())
                    for name, function in ordinary.functions.items():
                        if function.body is None or not function.public:
                            continue
                        self.assertEqual(Emitter(ordinary).program_export(name), Emitter(traced).program_export(name))
                        self.assertEqual(emit_shared(ordinary, name), emit_shared(traced, name))

    def test_default_off_does_not_import_or_construct_ledger(self):
        original_import = builtins.__import__
        def guarded(name, *args, **kwargs):
            if name == 'scope_origins' or name.endswith('.scope_origins'):
                raise AssertionError('default path imported an origin ledger')
            return original_import(name, *args, **kwargs)
        with patch('builtins.__import__', side_effect=guarded), patch(
                'surface.compiler.scope_origins.Builder', side_effect=AssertionError('default constructed a ledger')):
            for engine in ('probe', 'load', 'graph', 'check_parsed'):
                checked = self.checked(trace=False, engine=engine)
                self.assertFalse(hasattr(checked, '_scope_origin_ledger'))
                self.assertFalse(any(hasattr(n, '_scope_origin') for f in checked.functions.values() for n in walk(f.body)))

    def test_exact_bool_and_no_caller_trace_authority(self):
        for engine in ('probe', 'load', 'graph', 'check_parsed'):
            for value in (None, 0, 1, 'true', [], object()):
                with self.subTest(engine=engine, value=repr(value)), self.assertRaises(ValueError):
                    self.checked(trace=value, engine=engine)
        for api, args in ((probe, (self.source(),)), (load, ('unused.vive',)), (Graph, ('unused.vive',))):
            with self.assertRaises(TypeError):
                api(*args, origins=object())

    def test_normal_diagnostics_precede_origin_availability(self):
        invalids = (self.source().replace('Err(work_code)', 'Err(missing)'),
                    'module outside; pub run() -> Bool { return absent; }',
                    self.source().replace('Ok(v) :=', 'Ok(a,b) :='))
        for source in invalids:
            for engine in ('probe', 'load'):
                errors = []
                for trace in (False, True):
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(source=source, trace=trace, engine=engine)
                    error = caught.exception
                    errors.append((error.code, str(error), error.token.line, error.token.column))
                self.assertEqual(*errors)


def parser_token():
    from surface.compiler.model import Token
    return Token('', 1, 1)


if __name__ == '__main__':
    unittest.main()
