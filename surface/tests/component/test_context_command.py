"""Explicit query engines retain context revision and error boundaries."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import context
from surface.tests.component.test_resource_edits import interface

HERE=Path(__file__).resolve().parents[1]/'editing/provider-snapshot/fixtures'


class ContextCommand(unittest.TestCase):
    def setUp(self):
        temporary=tempfile.TemporaryDirectory();self.addCleanup(temporary.cleanup)
        root=Path(temporary.name);self.source=root/'client.vive'
        self.source.write_text((HERE/'client.vive').read_text());self.provider=root/'provider.vive'
        self.provider.write_text((HERE/'provider.vive').read_text())

    def invoke(self,*args):
        out,err=StringIO(),StringIO()
        with redirect_stdout(out),redirect_stderr(err):
            code=context.main([str(self.source),'--entry','choose',*map(str,args)])
        return code,out.getvalue(),err.getvalue()

    def test_default_and_explicit_engines_return_identical_closed_context(self):
        replies=[]
        for selected in (None,'interpreted','compiled'):
            extra=[] if selected is None else ['--core-query',selected]
            with patch('surface.compiler.core_interface.query',return_value=interface()) as query:
                code,out,err=self.invoke('--core-library',self.provider,*extra)
                self.assertEqual((code,err),(0,''));replies.append(json.loads(out))
                query.assert_called_once_with(self.provider,lake=None,engine=selected or 'interpreted')
        self.assertEqual(replies[0],replies[1]);self.assertEqual(replies[0],replies[2])
        self.assertIn('libraries unbound',replies[0]['boundaries']['revision'])
        self.assertEqual(replies[0]['boundaries']['core_admission'],'not-run')

    def test_engine_and_lake_require_provider_before_query(self):
        for options in (['--core-query','compiled'],['--lake','missing']):
            with patch('surface.compiler.core_interface.query') as query:
                code,out,err=self.invoke(*options)
                self.assertEqual((code,out),(2,''));self.assertEqual(json.loads(err)['code'],'E_ARGUMENT')
                query.assert_not_called()

    def test_refresh_error_does_not_return_context_or_fall_back(self):
        with patch('surface.compiler.core_interface.query',side_effect=RuntimeError('refresh failed')) as query:
            code,out,err=self.invoke('--core-library',self.provider,'--core-query','compiled')
            self.assertEqual((code,out),(2,''));self.assertEqual(json.loads(err)['status'],'tool-error')
            self.assertEqual(query.call_count,1)


if __name__=='__main__':unittest.main()
