"""All-marked count composition; independent runtime histories live beside Source."""
import json
from pathlib import Path
import unittest

from surface.tests.native import export, load
from surface.tests.structured_support import project
from surface.tests.component.test_owner_stack import library

HERE = Path(__file__).parents[1] / 'resources/count-four/scopes'


class CountScopeStack(unittest.TestCase):
    def check_text(self, text):
        return project({'source.vive': text}, library())

    def test_compact_four_marker_body_emits_both_call_strategies(self):
        checked = load(HERE / 'program.vive', library())
        self.assertEqual(checked.observation['failure_scope_report']['marked_owners'], 4)
        explicit = load(HERE / 'explicit-409.vive', library())
        self.assertEqual(checked.api('run'), explicit.api('run'))
        export(checked, 'run')
        export(checked, 'run', calls='shared')

    def test_nested_and_unmarked_acquisitions_keep_ordered_cleanup(self):
        rows = json.loads((HERE / 'PACKET.json').read_text())['refusal_neighbors']
        for row in rows:
            with self.subTest(case=row['id']):
                checked = load(HERE / row['source'], library())
                for entry in checked.api()['functions']:
                    export(checked, entry, calls='shared')

    def test_informed_propagation_client_keeps_the_public_contract(self):
        checked = load(HERE / 'propagation/program.vive', library())
        explicit = load(HERE / 'explicit-409.vive', library())
        self.assertEqual(checked.api('run'), explicit.api('run'))
        export(checked, 'run')
        export(checked, 'run', calls='shared')

    def test_two_and_three_marked_owners_have_source_only_controls(self):
        prefix = (HERE / 'program.vive').read_text().split('pub run(')[0]
        for count in (2, 3):
            names = 'abc'[:count]
            body = ''.join(f'using keep {name}:=open_{name}();' for name in names)
            body += 'for i in 0..limit {}'
            body += ''.join(f'closed_{name}:=finish({name})?;' for name in reversed(names))
            text = prefix + 'pub run(limit:Count)->Result[Total,Code]{' + body + 'return Ok(0);}'
            with self.subTest(count=count):
                checked = self.check_text(text)
                export(checked, 'run')
                export(checked, 'run', calls='shared')

if __name__ == '__main__':
    unittest.main()
