"""The maintained word-vector library uses existing checked owner bindings."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, export, load
import subprocess
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/stdlib/vector'
EDITS = ROOT / 'surface/tests/stdlib/vector-edits'
LIBRARY = ROOT / 'surface/std/vector.vive'


def edited(text, edits):
    for item in edits:
        if text.count(item['old']) != item['count']:
            raise AssertionError('frozen edit occurrence count differs')
        text = text.replace(item['old'], item['new'])
    return text


class StandardVector(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_public_library_and_vendored_bytes_have_exact_contracts(self):
        frozen = (PACKET / 'std/vector.vive').read_text()
        additions = [
            'pub len(view vec:Vector)->Result[Count,Refused] = vector_len[word];\n',
            'pub capacity(view vec:Vector)->Result[Count,Refused] = vector_capacity[word];\n',
            'pub get(view vec:Vector,index:Count)->Result[Value,Empty] = vector_read_word;\n',
            'pub insert(edit vec:Vector,index:Count,item:Value)->Result[Done,Refused] = vector_insert[word];\n',
            'pub remove(edit vec:Vector,index:Count)->Result[Value,Empty] = vector_remove[word];\n',
            'pub swap_remove(edit vec:Vector,index:Count)->Result[Value,Empty] = vector_swap_remove[word];\n',
            'pub swap(edit vec:Vector,i:Count,j:Count)->Result[Done,Refused] = vector_swap[word];\n',
            'pub clear(edit vec:Vector)->Result[Done,Refused] = vector_clear[word];\n',
            'pub truncate(edit vec:Vector,length:Count)->Result[Done,Refused] = vector_truncate[word];\n',
            'pub dedup(edit vec:Vector)->Result[Done,Refused] = vector_dedup[word];\n',
            'pub resize(edit vec:Vector,target:Count,value:Value)->Result[Done,Refused] = vector_resize_words;\n',
            '\npub replace(edit vec:Vector,index:Count,item:Value)->Result[Value,Empty] = vector_replace_word;\n',
        ]
        production = LIBRARY.read_text()
        for added in additions:
            self.assertEqual(production.count(added), 1)
            production = production.replace(added, '')
        original, separator, suffix = production.partition('\npub sum Search {')
        self.assertEqual(original, frozen)
        self.assertEqual(separator, '\npub sum Search {')
        self.assertTrue(suffix.startswith(' Found(Count), Missing, ReadRefused }\n'))
        self.assertEqual(suffix.count('pub find('), 1)
        with tempfile.TemporaryDirectory() as temporary:
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', Path(temporary))
            api = load(LIBRARY, provider).api()
            self.assertEqual(set(api['functions']), {'init', 'push', 'pop', 'release',
                'reserve', 'reserve_exact', 'shrink_to', 'shrink_to_fit', 'split_off', 'append', 'len', 'capacity', 'get', 'find', 'insert', 'remove', 'swap_remove', 'swap', 'clear', 'truncate', 'dedup', 'resize', 'replace', 'contains', 'is_empty'})
            for name in ('Count', 'Value'):
                self.assertEqual(api['domains']['std.vector.' + name], [0, '18446744073709551615'])
            self.assertEqual(api['functions']['append']['access'], {'vec': 'edit', 'donor': 'edit'})
            self.assertEqual(api['functions']['split_off']['result'],
                {'Result': ['std.vector.Vector', 'std.vector.Refused']})
            self.assertEqual(api['functions']['release']['access'], {'vec': 'take'})
            for name in ('len', 'capacity'):
                self.assertEqual(api['functions'][name]['access'], {'vec': 'view'})
                self.assertEqual(api['functions'][name]['result'],
                    {'Result': ['std.vector.Count', 'std.vector.Refused']})
            self.assertEqual(api['functions']['get']['access'], {'vec': 'view'})
            self.assertEqual(api['functions']['get']['result'],
                {'Result': ['std.vector.Value', 'std.vector.Empty']})
            self.assertTrue(api['functions']['append']['surface_only'])


    def test_edit_verbs_swap_clear_and_truncate_keep_their_contracts(self):
        with tempfile.TemporaryDirectory() as temporary:
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', Path(temporary))
            module = load(LIBRARY, provider)
            expected = {
                'swap': ('vector_swap<word>', [0,1,2], [['vec','std.vector.Vector'], ['i','std.vector.Count'], ['j','std.vector.Count']]),
                'clear': ('vector_clear<word>', [0], [['vec','std.vector.Vector']]),
                'truncate': ('vector_truncate<word>', [0,1], [['vec','std.vector.Vector'], ['length','std.vector.Count']]),
            }
            for name, (callee, inputs, parameters) in expected.items():
                fn = module.api(name)['functions'][name]
                self.assertEqual(fn['parameters'], parameters)
                self.assertEqual(fn['access'], {'vec':'edit'})
                self.assertEqual(fn['result'], {'Result':['std.vector.Done','std.vector.Refused']})
                self.assertTrue(fn['surface_only'])
                plan = module.observation['providers'][name]
                self.assertEqual(plan['callee'], callee)
                self.assertEqual(plan['inputs'], inputs)
                self.assertEqual(plan['ok'], {'outputs':[],'singleton':0})
                self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
                for formal in plan['formals']:
                    self.assertTrue(formal['entry'] and formal['ok'] and formal['err'])
                with self.assertRaises(Diagnostic) as caught:
                    export(module, name)
                self.assertEqual(caught.exception.code, 'S_ENTRY')
            cases = json.loads((EDITS/'CASES.json').read_text())
            arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
            reference = ROOT/'surface/tests/collections/vector/Reference.lean'
            rows = [{'status':'returned', 'words':case['words'], 'allocation_attempts':1,
                     'elements_held':0, 'fault':None} for case in cases]
            def interpreter_stack():
                import resource
                soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
                ceiling = 64<<20 if hard == resource.RLIM_INFINITY else min(64<<20, hard)
                resource.setrlimit(resource.RLIMIT_STACK, (ceiling, hard))
            with tempfile.TemporaryDirectory(dir=Path(temporary)) as work:
                root = Path(work)
                (root/'std').mkdir()
                shutil.copy2(LIBRARY, root/'std/vector.vive')
                shutil.copy2(EDITS/'application.vive', root/'application.vive')
                checked = load(root/'application.vive', provider)
                for mode in ('inline','shared'):
                    with self.subTest(calls=mode):
                        core, mapping = export(checked, 'run', calls=mode)
                        self.assertTrue(mapping)
                        self.assertIn('call vector_swap<word> ', core)
                        self.assertIn('call vector_clear<word> ', core)
                        self.assertIn('call vector_truncate<word> ', core)
                        target = Path(temporary)/('edits-'+mode+'.vive')
                        target.write_text(core)
                        self.core_admits(target)
                        result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                            'env', 'lean', '--run', reference, target, *arguments],
                            capture_output=True, text=True, timeout=120, preexec_fn=interpreter_stack)
                        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                        self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], rows)

    def test_split_application_emits_admitted_Core_in_both_modes(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            checked = load(PACKET / 'application.vive', provider)
            self.assertEqual(checked.api('run')['domains']['vector_split_client.Index'],
                [0, '18446744073709551615'])
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                target = directory / (mode + '.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_nominal_private_provider_and_native_entry_boundaries(self):
        fences = json.loads((PACKET / 'FENCES.json').read_text())
        base = (PACKET / 'application.vive').read_text()
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            shutil.copytree(PACKET / 'std', directory / 'std')
            provider = self.provider(ROOT / 'core/std/vector_transfer.vive', directory)
            for row in fences['refusals']:
                with self.subTest(case=row['id']):
                    path = directory / (row['id'] + '.vive')
                    checked = load(path, provider, source=edited(base, row['control_edits']))
                    if row['id'] == 'native-owner-entry':
                        export(checked, 'run')
                        owner = load(LIBRARY, provider)
                        with self.assertRaises(Diagnostic) as caught:
                            export(owner, 'append')
                    elif row['id'] == 'missing-checked-library':
                        with self.assertRaises(Diagnostic) as caught:
                            load(path, source=base)
                    else:
                        with self.assertRaises(Diagnostic) as caught:
                            load(path, provider, source=edited(base, row['candidate_edits']))
                    self.assertEqual(caught.exception.code, row['expected_code'])


if __name__ == '__main__':
    unittest.main()
