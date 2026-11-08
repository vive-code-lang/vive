"""Authored selector input boundaries, independent of compiler/worker facts."""
from dataclasses import FrozenInstanceError
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import ANY, patch

from surface.tools import custody_selection as selection

VALID = b'{"function":0,"function_span":[11,1,11,7],"statement":2,"head_span":[13,3,13,5]}'
EXPECTED = dict(function=0, function_span=[11,1,11,7], statement=2, head_span=[13,3,13,5])


class CustodySelections(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.path = self.root/'selection.json'
        self.path.write_bytes(VALID)
        process = patch('subprocess.Popen', side_effect=AssertionError('unexpected process'))
        process.start(); self.addCleanup(process.stop)

    def test_selected_ordinals_and_character_spans_have_owned_immutable_values(self):
        value = selection.parse_selection(VALID)
        self.assertEqual(value.as_json(), EXPECTED)
        self.assertEqual(value.function_span, (11,1,11,7))
        with self.assertRaises(FrozenInstanceError):
            value.function = 4
        with self.assertRaises(TypeError):
            value.function_span[0] = 4
        exposed = value.as_json()
        exposed['head_span'][1] = 99; exposed['statement'] = 42
        self.assertEqual(value.as_json(), EXPECTED)

    def test_full_byte_boundary_and_whitespace_preserve_selection(self):
        boundary = VALID+b' '*(1024-len(VALID))
        self.assertEqual(selection.parse_selection(boundary).as_json(), EXPECTED)
        with self.assertRaisesRegex(selection.SelectionError, 'exceeds 1024 bytes'):
            selection.parse_selection(boundary+b' ')
        # The byte bound precedes even invalid UTF-8/JSON decoding.
        with self.assertRaisesRegex(selection.SelectionError, 'exceeds 1024 bytes'):
            selection.parse_selection(boundary+b'\xff')

    def test_ordinals_have_no_unstated_word_or_source_position_ceiling(self):
        value = {**EXPECTED, 'function': 2**80, 'statement': 2**81,
                 'head_span': [2**82,1,2**82,2**83]}
        raw = json.dumps(value).encode()
        self.assertEqual(selection.parse_selection(raw).as_json(), value)

    def test_json_corruption_and_non_integer_numbers_refuse_with_adjacent_positive(self):
        malformed = [b'', b'\xff', b'\xef\xbb\xbf'+VALID, b'[]', b'null', VALID+b'{}',
            VALID[:-1], VALID.replace(b'"function":0', b'"function":0,"function":1'),
            VALID.replace(b'"function":0', b'"function":0.0'),
            VALID.replace(b'"statement":2', b'"statement":2e0'),
            VALID.replace(b'"statement":2', b'"statement":NaN'),
            VALID.replace(b'"statement":2', b'"statement":Infinity'),
            VALID.replace(b'"statement":2', b'"statement":-Infinity')]
        for raw in malformed:
            with self.subTest(raw=raw), self.assertRaises(selection.SelectionError):
                selection.parse_selection(raw)
            self.assertEqual(selection.parse_selection(VALID).as_json(), EXPECTED)

    def test_exact_fields_and_location_types_refuse_authority_or_ambiguous_locations(self):
        changes = [dict(function=True), dict(statement=False), dict(function=-1),
            dict(statement=-1), dict(function='0'), dict(statement=None),
            dict(function_span=[]), dict(function_span=[11,1,11]),
            dict(function_span=[11,1,12,7]), dict(function_span=[11,7,11,7]),
            dict(function_span=[11,8,11,7]), dict(function_span=[0,1,0,7]),
            dict(head_span=[13,0,13,5]), dict(head_span=[13,3,13,False]),
            dict(head_span=[13,3,13,5.0]), dict(head_span='13:3'),
            *[{key: 'offered'} for key in
              ('worker','profile','runtime','approval','trace','limits','hooks','artifact')]]
        for change in changes:
            with self.subTest(change=change), self.assertRaises(selection.SelectionError):
                selection.parse_selection(json.dumps({**EXPECTED, **change}).encode())
        for key in EXPECTED:
            with self.subTest(missing=key), self.assertRaises(selection.SelectionError):
                selection.parse_selection(json.dumps({k:v for k,v in EXPECTED.items() if k != key}).encode())
        self.assertEqual(selection.parse_selection(VALID).as_json(), EXPECTED)

    def test_regular_file_uses_one_bounded_read_and_accepts_ordinary_permissions(self):
        self.path.chmod(0o640)
        with patch.object(selection.os, 'read', wraps=os.read) as read:
            self.assertEqual(selection.read_selection(self.path).as_json(), EXPECTED)
        read.assert_called_once_with(ANY, 1025)
        self.assertEqual(self.path.stat().st_mode & 0o777, 0o640)

    def test_missing_nonregular_and_symlink_inputs_refuse_before_read(self):
        directory = self.root/'directory'; directory.mkdir()
        alias = self.root/'alias'; alias.symlink_to(self.path.name)
        fifo = self.root/'fifo'; os.mkfifo(fifo)
        with patch.object(selection.os, 'read') as read:
            for path in (self.root/'missing', directory, alias, fifo):
                with self.subTest(path=path.name), self.assertRaises(selection.SelectionError):
                    selection.read_selection(path)
        read.assert_not_called()

    def test_oversized_regular_file_refuses_without_decoding_or_reading(self):
        self.path.write_bytes(b'\xff'*1025)
        with patch.object(selection.os, 'read') as read:
            with self.assertRaisesRegex(selection.SelectionError, 'exceeds 1024 bytes'):
                selection.read_selection(self.path)
        read.assert_not_called()

    def test_replaced_equal_byte_path_and_changed_open_file_refuse(self):
        real_read = os.read
        for change in ('replace', 'append', 'mode'):
            self.path.write_bytes(VALID); self.path.chmod(0o640)

            def changed(fd, size):
                raw = real_read(fd, size)
                if change == 'replace':
                    other = self.root/'replacement'; other.write_bytes(VALID); other.chmod(0o640)
                    os.replace(other, self.path)
                elif change == 'append':
                    self.path.write_bytes(VALID+b' ')
                else:
                    self.path.chmod(0o600)
                return raw

            with self.subTest(change=change), patch.object(selection.os, 'read', side_effect=changed):
                with self.assertRaisesRegex(selection.SelectionError, 'changed during read'):
                    selection.read_selection(self.path)

    def test_opened_object_must_match_preflight_and_read_errors_are_controlled(self):
        other = self.root/'other'; other.write_bytes(VALID)
        real_open = os.open
        with patch.object(selection.os, 'open', side_effect=lambda *args: real_open(other, args[1])), \
             patch.object(selection.os, 'read') as read:
            with self.assertRaisesRegex(selection.SelectionError, 'changed during read'):
                selection.read_selection(self.path)
        read.assert_not_called()
        with patch.object(selection.os, 'read', side_effect=OSError('injected read failure')), \
             patch.object(selection.os, 'close', wraps=os.close) as close:
            with self.assertRaises(selection.SelectionError):
                selection.read_selection(self.path)
        self.assertEqual(close.call_count, 1)
        self.assertEqual(selection.read_selection(self.path).as_json(), EXPECTED)


if __name__ == '__main__':
    unittest.main()
