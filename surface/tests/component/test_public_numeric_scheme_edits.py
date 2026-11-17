"""Source-only public-scheme edits use complete defining-body revisions."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.component.test_public_numeric_schemes import CASES, sources
from surface.tests.native import load
from surface.tools import context, edit


class PublicNumericSchemeEdits(unittest.TestCase):
    def setUp(self):
        temporary=tempfile.TemporaryDirectory();self.addCleanup(temporary.cleanup)
        self.directory=Path(temporary.name)
        self.client=sources.materialize(self.directory,root='client_a')
        self.library=self.directory/'numeric_library.vive'
        self.original={p:p.read_bytes() for p in self.directory.glob('*.vive')}
        self.addCleanup(self.restore)
        self.old=CASES['freshness']['mutation_old']
        self.new=CASES['freshness']['mutation_new']
        self.assertEqual(self.library.read_text().count(self.old),1)

    def restore(self):
        for path,data in self.original.items():path.write_bytes(data)

    def assert_original(self):
        for path,data in self.original.items():self.assertEqual(path.read_bytes(),data)
        self.assertFalse(list(self.directory.glob('.*.edit-*')))

    def assert_checked(self,report):
        self.assertEqual(report['validation'],'surface-check-passed')
        self.assertEqual(report['core_admission'],'not-run')

    def assert_stale_without_publication(self,path,entry,revision,body):
        before={p:p.read_bytes() for p in self.original}
        with patch.object(edit.os,'replace') as publish:
            with self.assertRaises(edit.EditError) as caught:
                edit.apply(path,entry,revision,body)
            self.assertEqual(caught.exception.code,'E_STALE')
            publish.assert_not_called()
        self.assertEqual({p:p.read_bytes() for p in self.original},before)
        self.assertFalse(list(self.directory.glob('.*.edit-*')))

    def test_imported_body_change_invalidates_client_edit_without_changing_headers(self):
        before=edit.inspect(self.client,'run_count');self.assert_checked(before)
        self.assertEqual(before['revision_scope'],'complete-module-source-graph')
        self.assertEqual(before['body'],'{ return lib.maximum(a,b); }')
        client_api=load(self.client).api();library_api=load(self.library).api()
        changed=self.original[self.library].decode().replace(self.old,self.new,1).encode()
        self.library.write_bytes(changed)
        self.assertEqual(load(self.client).api(),client_api)
        self.assertEqual(load(self.library).api(),library_api)
        fresh=edit.inspect(self.client,'run_count');self.assert_checked(fresh)
        self.assertEqual(fresh['body'],before['body'])
        self.assertNotEqual(fresh['revision'],before['revision'])
        self.assert_stale_without_publication(self.client,'run_count',before['revision'],before['body'])
        applied=edit.apply(self.client,'run_count',fresh['revision'],fresh['body'])
        self.assertEqual(applied['status'],'applied');self.assert_checked(applied)
        self.assertEqual(applied['revision'],fresh['revision'])
        self.assertEqual(self.client.read_bytes(),self.original[self.client])
        self.assertEqual(self.library.read_bytes(),changed)
        checked=load(self.client)
        generated=[row['template_instance'] for row in checked.functions.values() if 'template_instance' in row]
        # The client graph includes every demanded wrapper instance, not just
        # the selected Count wrapper. This is Source validation, not execution.
        self.assertEqual(len(generated),4)
        self.assertEqual({row['argument'] for row in generated if row['declaration'].endswith('maximum')},
                         {'client_a.Count','client_a.Byte'})
        self.assertEqual(checked.api(),client_api)
        self.restore();self.assert_original()
        self.assertEqual(edit.inspect(self.client,'run_count')['revision'],before['revision'])

    def test_zero_instance_public_scheme_edit_retains_deferred_context_and_stale_guard(self):
        before=edit.inspect(self.library,'maximum');self.assert_checked(before)
        self.assertEqual(before['body'],'{ if a>b { return a; } return b; }')
        original=load(self.library);api=original.api();selected=original.api('maximum')
        details=context.describe(original,'maximum',dependencies=True)
        row=details['templates']['maximum']
        self.assertEqual(row['body'],before['body'])
        self.assertEqual(row['checking'],'per-closed-instance')
        self.assertEqual(row['instances'],[])
        body=before['body'].replace(self.old,self.new,1)
        applied=edit.apply(self.library,'maximum',before['revision'],body)
        self.assertEqual(applied['status'],'applied');self.assert_checked(applied)
        self.assertNotEqual(applied['revision'],before['revision'])
        expected=self.original[self.library].decode().replace(before['body'],body,1).encode()
        self.assertEqual(self.library.read_bytes(),expected)
        edited=load(self.library)
        self.assertEqual(edited.api(),api);self.assertEqual(edited.api('maximum'),selected)
        self.assertEqual(edited.functions,{})
        self.assertEqual(edited.observation['schemes']['maximum']['checked_instances'],[])
        details=context.describe(edited,'maximum',dependencies=True)
        self.assertEqual(details['templates']['maximum']['body'],body)
        self.assertEqual(details['templates']['maximum']['instances'],[])
        self.assert_stale_without_publication(self.library,'maximum',before['revision'],before['body'])
        fresh=edit.inspect(self.library,'maximum');self.assert_checked(fresh)
        restored=edit.apply(self.library,'maximum',fresh['revision'],before['body'])
        self.assertEqual(restored['status'],'applied');self.assert_checked(restored)
        self.assertEqual(restored['revision'],before['revision'])
        self.assert_original()


if __name__=='__main__':unittest.main()
