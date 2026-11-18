"""Source-authored search API; independent runtime cases live in vector-find."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
LIBRARY = ROOT/'surface/std/vector.vive'
PACKET = ROOT/'surface/tests/stdlib/vector-find'
CORE = ROOT/'core/std/vector_transfer.vive'


class StandardVectorFind(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_vendored_Source_and_exact_search_contract(self):
        production = LIBRARY.read_bytes()
        additions = [
            b'pub insert(edit vec:Vector,index:Count,item:Value)->Result[Done,Refused] = vector_insert[word];\n',
            b'pub remove(edit vec:Vector,index:Count)->Result[Value,Empty] = vector_remove[word];\n',
            b'pub swap_remove(edit vec:Vector,index:Count)->Result[Value,Empty] = vector_swap_remove[word];\n',
        ]
        additions.append(b'\npub replace(edit vec:Vector,index:Count,item:Value)->Result[Value,Empty] = vector_replace_word;\n')
        for added in additions:
            self.assertEqual(production.count(added), 1)
            production = production.replace(added, b'')
        self.assertEqual(production, (PACKET/'std/vector.vive').read_bytes())
        with tempfile.TemporaryDirectory() as temporary:
            provider = self.provider(CORE, Path(temporary))
            checked = load(LIBRARY, provider)
            api = checked.api('find')
            fn = api['functions']['find']
            self.assertEqual(fn['parameters'],
                             [['vec', 'std.vector.Vector'], ['key', 'std.vector.Value']])
            self.assertEqual(fn['access'], {'vec': 'view'})
            self.assertEqual(fn['result'], 'std.vector.Search')
            self.assertTrue(fn['surface_only'])
            self.assertEqual(api['sums']['std.vector.Search'],
                             [['Found', ['std.vector.Count']], ['Missing', []], ['ReadRefused', []]])
            self.assertEqual(api['resources'], ['std.vector.Vector'])
            self.assertEqual(api['domains']['std.vector.Value'], [0, '18446744073709551615'])
            self.assertEqual(api['domains']['std.vector.Count'], [0, '18446744073709551615'])
            with self.assertRaises(Diagnostic) as caught:
                export(checked, 'find')
            self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_existing_queries_keep_selected_contracts_and_checked_adapters(self):
        with tempfile.TemporaryDirectory() as temporary:
            provider = self.provider(CORE, Path(temporary))
            checked = load(LIBRARY, provider)
            for name, parameters, result, inputs in [
                ('len', [['vec', 'std.vector.Vector']],
                 {'Result': ['std.vector.Count', 'std.vector.Refused']}, [0]),
                ('capacity', [['vec', 'std.vector.Vector']],
                 {'Result': ['std.vector.Count', 'std.vector.Refused']}, [0]),
                ('get', [['vec', 'std.vector.Vector'], ['index', 'std.vector.Count']],
                 {'Result': ['std.vector.Value', 'std.vector.Empty']}, [0,1]),
            ]:
                with self.subTest(name=name):
                    api = checked.api(name)
                    fn = api['functions'][name]
                    self.assertEqual(fn['parameters'], parameters)
                    self.assertEqual(fn['access'], {'vec': 'view'})
                    self.assertEqual(fn['result'], result)
                    self.assertTrue(fn['surface_only'])
                    self.assertNotIn('std.vector.Search', api.get('sums', {}))
                    callee = 'vector_read_word' if name == 'get' else 'vector_'+name+'<word>'
                    plan, = [p for p in checked.observation['providers'].values()
                             if p['callee'] == callee]
                    self.assertEqual(plan['inputs'], inputs)
                    self.assertEqual(plan['ownerViews'], [0])


if __name__ == '__main__':
    unittest.main()
