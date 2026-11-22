"""Distinct nominal arguments keep their own closed instances."""
from collections import Counter
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import load


def graph_source():
    lines = ['module graph_budget;']
    lines += [f'pub domain N{i}=0..9;' for i in range(17)]
    lines += [f'id{i}[T](a:T)->T {{ return a; }}' for i in range(4)]
    for template in range(4):
        for domain in range(17):
            lines.append(f'pub run_{template}_{domain}(a:N{domain})->N{domain} '
                         f'{{ return id{template}(a); }}')
    return '\n'.join(lines)+'\n'


class PrivateNumericTemplateInstances(unittest.TestCase):
    def checked(self, source, directory):
        path = Path(directory)/'source.vive'
        path.write_text(source)
        return load(path)

    def instances(self, checked):
        return [row['template_instance'] for row in checked.functions.values()
                if 'template_instance' in row]

    def test_each_template_specializes_once_per_nominal(self):
        source = graph_source()
        with tempfile.TemporaryDirectory() as directory:
            checked = self.checked(source,directory)
            self.assertEqual(checked.api('run_0_0')['functions']['run_0_0'],
                             {'parameters':[['a','N0']],'result':'N0'})
            rows = self.instances(checked)
            self.assertEqual(len(rows),68)
            self.assertEqual(Counter(row['declaration'] for row in rows),
                             {f'id{i}':17 for i in range(4)})
            for template in range(4):
                self.assertEqual({r['argument'] for r in rows if r['declaration']==f'id{template}'},
                                 {f'N{i}' for i in range(17)})

if __name__ == '__main__':
    unittest.main()
