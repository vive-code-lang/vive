"""Immediate guards must precede every observation of a foreign payload."""
from copy import deepcopy
from importlib import import_module
import unittest


guard = import_module('surface.tests.resources.count-iteration.first_guard')
SOURCE = '\n' * 24 + guard.ANCHOR + '\n'
CORE = '''private proc scan
entry:
  call read_reader owner payload -> good bad
good:
  le payload 63 else trap
  copy payload output
bad:
  le payload 63 else trap
  copy payload output
trap:
  err
end
'''
MAP = dict(mappings=[dict(core_line=line, line=25, column=10) for line in (3, 5, 8)])


class FirstReadPayloadGuard(unittest.TestCase):
    def test_both_ordinary_exits_check_the_fresh_payload_first(self):
        result = guard.check(CORE, MAP, SOURCE)
        self.assertEqual([r['line'] for r in result[0]['guards']], [5, 8])

    def test_a_later_check_cannot_hide_a_widened_first_guard(self):
        for line in (5, 8):
            lines = CORE.splitlines()
            lines[line - 1] = lines[line - 1].replace(' 63 ', ' 18446744073709551615 ')
            with self.subTest(line=line), self.assertRaises(ValueError):
                guard.check('\n'.join(lines), MAP, SOURCE)

    def test_payload_copy_jump_or_wrong_slot_before_guard_fails(self):
        for instruction in ('copy payload output', 'jump checked', 'le owner 63 else trap'):
            for line in (5, 8):
                lines = CORE.splitlines(); lines[line - 1] = instruction
                with self.subTest(line=line, instruction=instruction), self.assertRaises(ValueError):
                    guard.check('\n'.join(lines), MAP, SOURCE)

    def test_maps_cannot_move_duplicate_or_escape_the_product(self):
        for change in ('wrong-site', 'duplicate', 'outside', 'missing'):
            mapping = deepcopy(MAP)
            if change == 'wrong-site': mapping['mappings'][1]['line'] = 26
            elif change == 'duplicate': mapping['mappings'].append(mapping['mappings'][0])
            elif change == 'outside': mapping['mappings'][1]['core_line'] = 100
            else: mapping['mappings'].pop()
            with self.subTest(change=change), self.assertRaises(ValueError):
                guard.check(CORE, mapping, SOURCE)

    def test_merged_exits_missing_call_or_changed_source_fails_closed(self):
        for text, source in ((CORE.replace('-> good bad', '-> good good'), SOURCE),
                             (CORE.replace('read_reader', 'other_reader'), SOURCE),
                             (CORE, SOURCE.replace('read_reader', 'other_reader'))):
            with self.subTest(text=text, source=source), self.assertRaises(ValueError):
                guard.check(text, MAP, source)


if __name__ == '__main__':
    unittest.main()
