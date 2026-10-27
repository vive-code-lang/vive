"""Transport failures must not masquerade as usable checked declarations."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler.core_interface import query


class CheckedQueryBoundary(unittest.TestCase):
    def invoke(self, stdout, code=0, stderr=''):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'input.vive'
            source.write_text('unused by transport fixture')
            result = subprocess.CompletedProcess([], code, stdout, stderr)
            with patch('compiler.core_interface.subprocess.run', return_value=result):
                return query(source, lake=sys.executable)

    def test_rejected_program_cannot_publish_partial_json(self):
        with self.assertRaisesRegex(RuntimeError, 'rejected the program'):
            self.invoke('{"procedures":[],"nominals":[]}', 1, 'ticket must be vacant')

    def test_toolchain_shim_keeps_its_executable_name(self):
        with tempfile.TemporaryDirectory() as directory:
            shim = Path(directory) / 'lake'
            shim.symlink_to(sys.executable)
            source = Path(directory) / 'input.vive'; source.write_text('')
            result = subprocess.CompletedProcess([], 0, '{"procedures":[],"nominals":[]}', '')
            with patch('compiler.core_interface.subprocess.run', return_value=result) as run:
                query(source, lake=shim)
                self.assertEqual(run.call_args.args[0][0], str(shim))

    def test_non_json_or_wrong_envelope_is_not_an_interface(self):
        for text in ('partial {', 'null', '[]', '{}', '{"procedures":{},"nominals":[]}',
                     '{"procedures":[{"name":false}],"nominals":[]}'):
            with self.subTest(text=text), self.assertRaises(RuntimeError):
                self.invoke(text)

    def test_query_preserves_unknown_metadata_for_inspection(self):
        # Query tooling is not a lowering whitelist; it must not silently erase
        # nested type data or future metadata while displaying a Core contract.
        interface = {'procedures': [{'name': 'p', 'formals': [
            {'name': 'loan', 'ty': {'kind': 'ref', 'element': {'kind': 'nominal',
             'name': 'Box', 'arguments': [{'kind': 'parameter', 'name': 'T'}]}},
             'entry': False, 'ok': True, 'err': False, 'loanFrom': 'source'}]}],
            'nominals': [], 'futureMetadata': {'value': [3, 1, 2]}}
        self.assertEqual(self.invoke(json.dumps(interface)), interface)
