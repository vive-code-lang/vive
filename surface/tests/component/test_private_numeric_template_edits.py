"""UNRUN draft: ordinary authored-template edits validate every demanded instance."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.native import Diagnostic, load
from surface.tools import context, edit

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/inference/private-numeric-generics'
FORECAST=json.loads((PACKET/'normal-tools/CASES.json').read_text())
PUBLIC=json.loads((PACKET/'CASES.json').read_text())['api_literal']
EXPAND=('run_byte','run_twin','run_repeated','run_literals')


class PrivateNumericTemplateEdits(unittest.TestCase):
    def setUp(self):
        temporary=tempfile.TemporaryDirectory();self.addCleanup(temporary.cleanup)
        self.path=Path(temporary.name)/'candidate.vive'
        self.original=(PACKET/'candidate.vive').read_bytes()
        self.path.write_bytes(self.original)
        self.expected_api=dict(PUBLIC)
        self.expected_api['fingerprint']=hashlib.sha256(json.dumps(PUBLIC,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()

    def assert_context(self, program, body):
        details=context.describe(program,'run_count',expand=EXPAND,dependencies=True)
        self.assertEqual(set(details['templates']),{'max'})
        template=details['templates']['max']
        self.assertEqual(template['body'],body)
        self.assertEqual(template['type_parameters'],['T'])
        self.assertEqual(template['parameters'],[['a','T'],['b','T']])
        self.assertEqual(template['result'],'T')
        generated={name:row for name,row in details['functions'].items() if 'template_instance' in row}
        self.assertEqual(len(generated),3)
        self.assertEqual(set(template['instances']),set(generated))
        self.assertTrue(all(row.get('body')!=body for row in details['functions'].values()))
        self.assertEqual(details['boundaries']['core_admission'],'not-run')

    def test_invalid_min_stale_and_exact_restore_through_existing_editor(self):
        bodies=FORECAST['bodies'];before=edit.inspect(self.path,'max')
        self.assertEqual(before['body'],bodies['max'])
        self.assertEqual(before['validation'],'surface-check-passed')
        self.assertEqual(before['core_admission'],'not-run')
        original_program=load(self.path)
        self.assertEqual(original_program.api(),self.expected_api)
        self.assert_context(original_program,bodies['max'])
        with patch.object(edit.os,'replace') as publish:
            with self.assertRaises(Diagnostic) as error:
                edit.apply(self.path,'max',before['revision'],bodies['invalid'])
            self.assertEqual(error.exception.code,'S_CONSTANT')
            publish.assert_not_called()
        self.assertEqual(self.path.read_bytes(),self.original)
        self.assertEqual(edit.inspect(self.path,'max')['revision'],before['revision'])
        self.assertFalse(list(self.path.parent.glob('.*.edit-*')))
        applied=edit.apply(self.path,'max',before['revision'],bodies['min'])
        self.assertEqual(applied['status'],'applied')
        self.assertEqual(applied['validation'],'surface-check-passed')
        self.assertEqual(applied['core_admission'],'not-run')
        self.assertNotEqual(applied['revision'],before['revision'])
        expected=self.original.decode().replace(bodies['max'],bodies['min'],1).encode()
        self.assertEqual(self.path.read_bytes(),expected)
        edited_program=load(self.path)
        self.assertEqual(edited_program.api(),self.expected_api)
        self.assert_context(edited_program,bodies['min'])
        with self.assertRaises(edit.EditError) as stale:
            edit.apply(self.path,'max',before['revision'],bodies['max'])
        self.assertEqual(stale.exception.code,'E_STALE')
        self.assertEqual(self.path.read_bytes(),expected)
        fresh=edit.inspect(self.path,'max')
        self.assertEqual(fresh['body'],bodies['min'])
        self.assertEqual(fresh['revision'],applied['revision'])
        restored=edit.apply(self.path,'max',fresh['revision'],bodies['max'])
        self.assertEqual(restored['revision'],before['revision'])
        self.assertEqual(self.path.read_bytes(),self.original)
        restored_program=load(self.path)
        self.assertEqual(restored_program.api(),self.expected_api)
        self.assert_context(restored_program,bodies['max'])

    def test_generated_instances_gain_no_authored_edit_or_public_entry_permission(self):
        program=load(self.path);before=edit.inspect(self.path,'max')
        generated=[name for name,row in program.functions.items() if 'template_instance' in row]
        self.assertEqual(len(generated),3)
        for name in generated:
            for operation in (lambda:edit.inspect(self.path,name),
                              lambda:edit.apply(self.path,name,before['revision'],'{ return 0; }')):
                with self.subTest(instance=name),self.assertRaises(edit.EditError) as error:
                    operation()
                self.assertEqual(error.exception.code,'E_ENTRY')
                self.assertEqual(self.path.read_bytes(),self.original)
        for name in [*generated,'max']:
            with self.subTest(api_entry=name),self.assertRaises(Diagnostic) as error:
                program.api(name)
            self.assertEqual(error.exception.code,'S_ENTRY')
        with self.assertRaises(edit.EditError) as error:
            context.describe(program,'max',dependencies=True)
        self.assertEqual(error.exception.code,'E_ENTRY')
        self.assertEqual(self.path.read_bytes(),self.original)


if __name__=='__main__':unittest.main()
