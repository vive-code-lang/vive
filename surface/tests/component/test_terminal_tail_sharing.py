"""Private tail sharing preserves binding identity, source origins and admission."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, load
from surface.tests.component.test_failure_scope_experiment import exports, probe
from surface.tests.component.test_loop_failure_scopes import HERE,library,source


def shared(text):
    return probe(text,library(),source_name='reader.vive',experimental_loops=True,terminal_sharing=True)


def rewrites(checked):
    return checked.observation['failure_scope_report']['terminal_sharing']['rewrites']


class TerminalTailSharing(unittest.TestCase):
    def test_opt_in_redirects_only_the_identical_tail_of_a_checked_loop(self):
        for policy in ('keep','replace'):
            text=source(policy);value=shared(text)
            self.assertEqual(rewrites(value),1)
            self.assertTrue(value.observation['failure_scope_report']['ownership_checked'])
            self.assertFalse(value.observation['failure_scope_report']['public_admission'])
            for emitted,mapping in exports(value, 'run'):
                self.assertIn('call close_reader ',emitted);self.assertTrue(mapping)
            original=probe(text,library(),source_name='reader.vive',experimental_loops=True)
            off=probe(text,library(),source_name='reader.vive',experimental_loops=True,terminal_sharing=False)
            self.assertNotIn('terminal_sharing',original.observation['failure_scope_report'])
            self.assertEqual(exports(original, 'run'), exports(off, 'run'))
            self.assertEqual(value.api(),original.api())

    def test_frozen_narrowing_shadow_and_nested_shapes_keep_distinct_bindings(self):
        for policy in ('keep','replace'):
            original=source(policy)
            narrow=original.replace('return Ok(total);','return Ok(Total(Small(value)));')
            shadow=original.replace('if mode==4 && i==2 {','if mode==4 && i==2 { total:Total:=7;')
            nested=(HERE/'terminal-sharing/nested.vive.in').read_text().replace('@POLICY@',policy)
            for text,count in ((narrow,1),(shadow,0),(nested,0)):
                with self.subTest(policy=policy,count=count):
                    value=shared(text);self.assertEqual(rewrites(value),count)
            value=shared(narrow)
            _, mapping = exports(value, 'run')[0]
            narrow_line = next(i for i, line in enumerate(narrow.splitlines(), 1)
                               if line.startswith('  return Ok(Total(Small(value)))'))
            self.assertTrue(any(row['line'] == narrow_line for row in mapping))

    def test_unused_result_binder_can_change_but_returned_close_values_cannot(self):
        renamed=source().replace('if mode==4 && i==2 { done:=','if mode==4 && i==2 { closed:=')
        self.assertEqual(rewrites(shared(renamed)),1)
        used=source().replace('return Ok(total);','return Ok(Total(done));')
        self.assertEqual(rewrites(shared(used)),0)

    def test_origin_merge_retains_exact_original_and_shared_statement_spans(self):
        text=source();report=shared(text).observation['failure_scope_report']['terminal_sharing']
        self.assertEqual(len(report['origins']),1);row=report['origins'][0]
        self.assertEqual(row['replacement'],'break');self.assertEqual(row['loop'],dict(source='reader.vive',line=21,column=3))
        def excerpt(span):
            self.assertEqual(span['source'],'reader.vive')
            start,end=span['start'],span['end'];self.assertEqual(start['line'],end['line'])
            return text.splitlines()[start['line']-1][start['column']-1:end['column']-1]
        for key in ('original_tail','shared_tail'):
            self.assertEqual(list(map(excerpt,row[key])),['done:=close_reader(h)?;','return Ok(total);'])
        self.assertNotEqual(row['original_tail'],row['shared_tail'])

    def test_internal_flag_requires_its_probe_and_public_owners_require_a_finalizer(self):
        with self.assertRaises(Diagnostic) as caught:probe(source(),library(),terminal_sharing=True)
        self.assertEqual(caught.exception.code,'S_SCOPE')
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'reader.vive';path.write_text(source().replace('resource Reader using','pub resource Reader using'))
            with self.assertRaises(Diagnostic) as caught:load(path,library())
            self.assertEqual(caught.exception.code,'S_RESOURCE')


if __name__=='__main__':unittest.main()
