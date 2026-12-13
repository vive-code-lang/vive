"""Explicit query engines retain context revision and error boundaries."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from surface.tools import context
from surface.tools import core_interface

HERE=Path(__file__).resolve().parents[1]/'editing/provider-snapshot/fixtures'


class ContextCommand(unittest.TestCase):
    source = HERE / 'client.vive'
    provider = HERE / 'provider.vive'

    def invoke(self,*args):
        out,err=StringIO(),StringIO()
        with redirect_stdout(out),redirect_stderr(err):
            code=context.main([str(self.source),'--entry','choose',*map(str,args)])
        return code,out.getvalue(),err.getvalue()

    def test_default_and_explicit_engines_return_identical_closed_context(self):
        with patch.dict('os.environ', LAKE=''):
            code, out, err = self.invoke('--core-library', self.provider)
            self.assertEqual((code, err), (0, ''))
            expected = json.loads(out)
        interface = core_interface.query(self.provider, engine='surface')
        for selected in ('interpreted', 'compiled'):
            with patch('surface.tools.core_interface.query', return_value=interface) as query:
                code, out, err = self.invoke('--core-library', self.provider, '--core-query', selected)
                self.assertEqual((code, err), (0, ''))
                self.assertEqual(json.loads(out), expected)
                query.assert_called_once_with(self.provider, lake=None, engine=selected)
        self.assertIn('libraries unbound', expected['boundaries']['revision'])
        self.assertEqual(expected['boundaries']['core_admission'], 'checked')

    def test_engine_and_lake_require_provider_before_query(self):
        for options in (['--core-query','compiled'],['--lake','missing']):
            with patch('surface.tools.core_interface.query') as query:
                code,out,err=self.invoke(*options)
                self.assertEqual((code,out),(2,''));self.assertEqual(json.loads(err)['code'],'E_ARGUMENT')
                query.assert_not_called()

    def test_refresh_error_does_not_return_context_or_fall_back(self):
        with patch('surface.tools.core_interface.query',side_effect=RuntimeError('refresh failed')) as query:
            code,out,err=self.invoke('--core-library',self.provider,'--core-query','compiled')
            self.assertEqual((code,out),(2,''));self.assertEqual(json.loads(err)['status'],'tool-error')
            self.assertEqual(query.call_count,1)


if __name__=='__main__':unittest.main()
