"""Independent API boundaries for graph instances and authored cloned syntax.

No emission or runtime: those retain their separate expansion/slot budgets.
"""
from collections import Counter
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, load


def graph_source(*, exceed=False):
    lines = ['module graph_budget;']
    lines += [f'pub domain N{i}=0..9;' for i in range(16)]
    lines += [f'id{i}[T](a:T)->T {{ return a; }}' for i in range(4)]
    for template in range(4):
        for domain in range(16):
            lines.append(f'pub run_{template}_{domain}(a:N{domain})->N{domain} '
                         f'{{ return id{template}(a); }}')
    if exceed:
        lines += ['id4[T](a:T)->T { return a; }',
                  'pub run_extra(a:N0)->N0 { return id4(a); }']
    return '\n'.join(lines)+'\n'


def clone_source(assignments):
    lines = ['module clone_budget;', 'id[T](a:T)->T {', '  x:T := a;']
    lines += ['  x = x;']*assignments
    lines += ['  return x;', '}']
    for domain in range(16):
        lines += [f'pub domain N{domain}=0..9;',
                  f'pub run_{domain}(a:N{domain})->N{domain} {{ return id(a); }}']
    return '\n'.join(lines)+'\n'


class PrivateNumericTemplateInstanceBudgets(unittest.TestCase):
    def checked(self, source, directory):
        path = Path(directory)/'source.vive'
        path.write_text(source)
        return load(path)

    def instances(self, checked):
        return [row['template_instance'] for row in checked.functions.values()
                if 'template_instance' in row]

    def test_64_graph_instances_with_four_independent_templates_admit_api(self):
        source = graph_source()
        self.assertEqual(source.count('[T]'),4)
        self.assertEqual(source.count('pub run_'),64)
        self.assertEqual(source.count('pub domain '),16)
        with tempfile.TemporaryDirectory() as directory:
            checked = self.checked(source,directory)
            self.assertEqual(checked.api('run_0_0')['functions']['run_0_0'],
                             {'parameters':[['a','N0']],'result':'N0'})
            rows = self.instances(checked)
            self.assertEqual(len(rows),64)
            self.assertEqual(Counter(row['declaration'] for row in rows),
                             {f'id{i}':16 for i in range(4)})
            for template in range(4):
                self.assertEqual({r['argument'] for r in rows if r['declaration']==f'id{template}'},
                                 {f'N{i}' for i in range(16)})

    def test_65th_graph_instance_refuses_below_each_template_limit(self):
        source = graph_source(exceed=True)
        self.assertEqual(source.count('[T]'),5)
        self.assertEqual(source.count('pub run_'),65)
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(Diagnostic) as caught:
            self.checked(source,directory)
        self.assertEqual(caught.exception.code,'S_LIMIT')
        self.assertEqual(caught.exception.message,
                         'numeric template instances exceed 16 per template or 64 per graph')
        # The fifth template has just one requested nominal; the previous four
        # each request exactly16. No template requests a seventeenth instance.

    def test_16384_authored_cloned_nodes_admit_api_at_sixteen_instances(self):
        source = clone_source(509)
        self.assertEqual(source.count('  x = x;'),509)
        self.assertEqual(source.count('pub run_'),16)
        # Independent literal accounting: header/declaration2 +bind2
        # +509 assignments*2 +return2 =1024; sixteen instances =16384.
        with tempfile.TemporaryDirectory() as directory:
            checked = self.checked(source,directory)
            self.assertEqual(checked.api('run_0')['functions']['run_0'],
                             {'parameters':[['a','N0']],'result':'N0'})
            rows = self.instances(checked)
            self.assertEqual(len(rows),16)
            self.assertEqual({row['declaration'] for row in rows},{'id'})
            self.assertEqual({row['argument'] for row in rows},{f'N{i}' for i in range(16)})

    def test_16416_authored_cloned_nodes_refuse_before_sixteenth_clone(self):
        source = clone_source(510)
        self.assertEqual(source.count('  x = x;'),510)
        self.assertEqual(source.count('pub run_'),16)
        # One extra assignment gives1026 perinstance and16416 overall;
        # the graph still requests only16 instances of one template.
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(Diagnostic) as caught:
            self.checked(source,directory)
        self.assertEqual(caught.exception.code,'S_LIMIT')
        self.assertEqual(caught.exception.message,'numeric template cloned syntax exceeds 16384 nodes')


if __name__ == '__main__':
    unittest.main()
