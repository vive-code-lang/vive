"""Independent scope/contract expectations for read-only agent context."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.compiler.frontend import Checked, Diagnostic
from surface.compiler.core_calls import CoreLibrary
from surface.tools import context, edit
from surface.tests.fixtures.providers import owner_interface as interface

SOURCE = '''module context;
domain Count = 0..7;
domain Tiny = 0..1;
domain Code = 0..7;
domain Unrelated = 0..99;
sum Report { Good(Count), Bad(Code) }
inc(n) -> Count { return n + 1; }
choose(flag:Bool,n:Count) -> Report {
  if flag { return Good(inc(Count(Tiny(n)))); }
  return Bad(0);
}
pub run(flag:Bool,n:Count) -> Report { return choose(flag,n); }
pub other(n:Unrelated) -> Unrelated { return n; }
'''


class FunctionContext(unittest.TestCase):
    def test_selected_body_and_closed_nominal_contracts(self):
        result = context.describe(Checked(SOURCE), 'choose')
        self.assertEqual(set(result['functions']), {'choose', 'inc'})
        self.assertEqual(result['domains'], {'Count':[0,7], 'Tiny':[0,1], 'Code':[0,7]})
        self.assertEqual(result['sums'], {'Report':[['Good',['Count']],['Bad',['Code']]]})
        self.assertEqual(result['functions']['inc']['parameters'], [['n','Count']])
        self.assertEqual(result['functions']['choose']['calls'], ['inc'])
        self.assertEqual(result['callers'], ['run'])
        self.assertEqual(result['omitted_functions'], 2)
        self.assertNotIn('return n + 1', result['functions']['inc']['body'])
        self.assertIn('Tiny(n)', result['functions']['choose']['body'])

    def test_expansion_retains_exact_bodies_and_new_dependencies(self):
        result = context.describe(Checked(SOURCE), 'run', ['choose', 'inc'])
        self.assertEqual(set(result['functions']), {'run','choose','inc'})
        for name in result['functions']:
            start, end = edit.body_span(SOURCE, name)
            self.assertEqual(result['functions'][name]['body'], SOURCE[start:end])
        self.assertIn('Tiny', result['domains'])
        self.assertNotIn('Unrelated', result['domains'])

    def test_dependency_request_closes_multiple_levels_without_unrelated_bodies(self):
        checked = Checked(SOURCE)
        result = context.describe(checked, 'run', dependencies=True)
        self.assertEqual(set(result['functions']), {'run','choose','inc'})
        self.assertEqual(result, context.describe(checked, 'run', ['choose','inc']))
        self.assertIn('return n + 1', result['functions']['inc']['body'])
        self.assertIn('Tiny', result['domains'])

    def test_dependency_request_includes_shared_callee_once(self):
        source = '''module diamond; domain N=0..7;
        leaf(n)->N{return n;} left(n)->N{return leaf(n);}
        right(n)->N{return leaf(n);}
        pub run(n:N)->N{return left(n)+right(n);}'''
        result = context.describe(Checked(source), 'run', dependencies=True)
        self.assertEqual(set(result['functions']), {'run','left','right','leaf'})
        self.assertEqual(sum(v['body'].count('return n;') for v in result['functions'].values()), 1)

    def test_nested_match_types_and_same_layout_nominals_are_retained(self):
        source = '''module nested; domain A=0..3; domain B=0..3; domain Narrow=0..1;
        sum Event { X(A), Y(B) }
        pick(e:Event)->A{match e{X(x)=>{return A(Narrow(x));}Y(y)=>{return A(y);}}}
        pub run(a:A)->A{return pick(X(a));}'''
        result = context.describe(Checked(source), 'pick')
        self.assertEqual(result['domains'], {'A':[0,3],'B':[0,3],'Narrow':[0,1]})
        self.assertEqual(result['sums']['Event'], [['X',['A']],['Y',['B']]])

    def test_unknown_selection_or_expansion_refuses(self):
        for entry, expand in [('absent', []), ('run', ['absent'])]:
            with self.subTest(entry=entry, expand=expand), self.assertRaises(edit.EditError):
                context.describe(Checked(SOURCE), entry, expand)

    def test_real_result_helper_does_not_pull_unrelated_entry_bodies(self):
        source = (ROOT/'surface/tests/parameters/program.vive').read_text()
        result = context.describe(Checked(source), 'join')
        self.assertEqual(set(result['functions']), {'join'})
        self.assertEqual(result['domains'], {'N':[0,3]})
        self.assertEqual(set(result['sums']), {'Report'})
        self.assertEqual(result['callers'], ['combine','copy','nested'])

    def test_owner_contract_includes_implicit_terminal_handler(self):
        base = ROOT/'surface/tests/resources/owned'
        prefix = (base/'program.vive').read_text().split('sum Report')[0]
        source = prefix + 'inspect(edit h:ExitResource)->Value{return 0;}'
        checked = Checked(source, CoreLibrary(base/'library.vive', interface()))
        result = context.describe(checked, 'inspect')
        self.assertEqual(result['resources'], {'ExitResource':{'trap_finalizer':'close_owner'}})
        self.assertEqual(set(result['functions']), {'inspect','close_owner'})
        self.assertEqual(result['functions']['inspect']['parameters'], [['h','ExitResource','edit']])
        self.assertEqual(result['functions']['close_owner']['parameters'], [['owner','ExitResource','take']])
        self.assertEqual(result['functions']['inspect']['calls'], [])
        self.assertEqual(set(result['domains']), {'Value','Done','Code'})
        self.assertEqual(result['boundaries']['custody'], 'no flow-sensitive obligation map')
        self.assertEqual(result, context.describe(checked, 'inspect', dependencies=True))
        with self.assertRaises(edit.EditError): context.describe(checked, 'close_owner')

    def test_cli_is_read_only_and_revision_changes_on_unrelated_edit(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'module.vive'; path.write_text(SOURCE)
            command = [sys.executable, str(ROOT/'surface/tools/context.py'), str(path), '--entry', 'choose']
            result = subprocess.run(command, capture_output=True, text=True, check=True)
            first = json.loads(result.stdout)
            self.assertEqual(path.read_text(), SOURCE)
            self.assertEqual(first['revision'], edit.revision(path.read_bytes()))
            path.write_text(SOURCE + '// unrelated snapshot change\n')
            second = context.inspect(path, 'choose')
            self.assertNotEqual(first['revision'], second['revision'])
            self.assertEqual(first['functions'], second['functions'])

    def test_invalid_module_has_no_successful_partial_context(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'module.vive'; path.write_text(SOURCE.replace('return n;', 'return missing;'))
            with self.assertRaises(Diagnostic): context.inspect(path, 'choose')
            result = subprocess.run([sys.executable, str(ROOT/'surface/tools/context.py'), str(path), '--entry', 'choose'],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, '')
            self.assertEqual(json.loads(result.stderr)['diagnostic']['code'], 'S_NAME')


if __name__ == '__main__': unittest.main()
