"""Closed numeric instances expose origins while retaining one authored template body."""
import hashlib
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, load
from surface.tools import context
from surface.tools.edit import EditError

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/inference/private-numeric-generics'
CASES = json.loads((PACKET/'CASES.json').read_text())
EXPAND = ('run_byte','run_twin','run_repeated','run_literals')
REQUESTS = {
    'Count':[('run_count',9,48)],
    'Byte':[('run_byte',10,44),('run_repeated',13,12),
            ('run_repeated',14,13),('run_literals',18,35)],
    'Twin':[('run_twin',11,44)],
}
BODY = '{\n  if a<b { return b; }\n  return a;\n}'


class PrivateNumericTemplateContext(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.candidate = load(PACKET/'candidate.vive')
        cls.control = load(PACKET/'concrete-control.vive')

    def instances(self, functions):
        rows = [(name,row) for name,row in functions.items() if 'template_instance' in row]
        self.assertEqual(len(rows), 3)
        result = {}
        for name,row in rows:
            origin = row['template_instance']
            self.assertEqual(set(origin), {'declaration','binder','argument','requests'})
            self.assertEqual(origin['declaration'], 'max')
            self.assertEqual(origin['binder'], 'T')
            self.assertNotIn(origin['argument'], result)
            self.assertIn(origin['argument'], REQUESTS)
            self.assertEqual(row['parameters'], [['a',origin['argument']],['b',origin['argument']]])
            self.assertEqual(row['result'], origin['argument'])
            self.assertFalse(row['public'])
            actual = []
            for request in origin['requests']:
                self.assertEqual(set(request), {'function','source','line','column','ordinal'})
                self.assertEqual(Path(request['source']).resolve(), (PACKET/'candidate.vive').resolve())
                self.assertEqual(request['ordinal'], 0)
                actual.append((request['function'],request['line'],request['column']))
            self.assertEqual(sorted(actual), sorted(REQUESTS[origin['argument']]))
            result[origin['argument']] = (name,row)
        self.assertEqual(set(result), {'Count','Byte','Twin'})
        return result

    def test_inspect_provenance_is_closed_exact_nominal_and_api_stays_concrete(self):
        instances = self.instances(self.candidate.observation['functions'])
        self.assertNotEqual(instances['Count'][0], instances['Twin'][0])
        # Equal domain bounds do not merge these distinct nominal instances.
        self.assertEqual(CASES['instances']['distinct_checked_instances'], 3)
        self.assertEqual(sum(len(row[1]['template_instance']['requests']) for row in instances.values()), 6)
        expected = CASES['api_literal']
        wire = json.dumps(expected, sort_keys=True, separators=(',', ':')).encode()
        self.assertEqual(self.candidate.api(), dict(expected,fingerprint=hashlib.sha256(wire).hexdigest()))
        self.assertEqual(self.candidate.api(), self.control.api())
        for name,row in self.candidate.observation['functions'].items():
            if name in expected['functions']:
                self.assertNotIn('template_instance', row)
        for row in self.control.observation['functions'].values():
            self.assertNotIn('template_instance', row)

    def test_context_retains_one_original_body_with_separate_generated_rows(self):
        details = context.describe(self.candidate,'run_count',expand=EXPAND,dependencies=True)
        instances = self.instances(details['functions'])
        self.assertEqual(set(details['templates']), {'max'})
        template = details['templates']['max']
        self.assertEqual(template['type_parameters'], ['T'])
        self.assertEqual(template['parameters'], [['a','T'],['b','T']])
        self.assertEqual(template['result'], 'T')
        self.assertFalse(template['public'])
        self.assertEqual(template['header'], 'max[T](a:T,b:T)->T ')
        self.assertEqual(template['body'], BODY)
        self.assertEqual(set(template['instances']), {name for name,_ in instances.values()})
        self.assertEqual(Path(template['source']).resolve(), (PACKET/'candidate.vive').resolve())
        for name,row in instances.values():
            self.assertEqual(row['body'], 'generated closed instance; authored body in templates.max')
            self.assertEqual(row['template_instance'], self.candidate.observation['functions'][name]['template_instance'])
        self.assertEqual(sum(row.get('body')==BODY for row in details['functions'].values()), 0)
        control = context.describe(self.control,'run_count',expand=EXPAND,dependencies=True)
        self.assertNotIn('templates', control)
        for row in control['functions'].values():
            self.assertNotIn('template_instance', row)

    def test_selection_does_not_grant_original_template_entry_or_implicit_body_expansion(self):
        details = context.describe(self.candidate,'run_count')
        self.assertEqual(set(details['templates']), {'max'})
        self.assertEqual(details['templates']['max']['body'], 'omitted; use --dependencies')
        self.assertEqual(len(details['templates']['max']['instances']), 1)
        with self.assertRaises(EditError) as caught:
            context.describe(self.candidate,'max',dependencies=True)
        self.assertEqual(caught.exception.code, 'E_ENTRY')
        with self.assertRaises(Diagnostic) as caught:
            self.candidate.api('max')
        self.assertEqual(caught.exception.code, 'S_ENTRY')


if __name__ == '__main__':
    unittest.main()
