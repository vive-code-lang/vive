"""Linked partition regressions; independent behavior lives in the sibling suite."""
from copy import deepcopy
from dataclasses import replace
import json
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

from surface.compiler.checking import Checked
from surface.compiler.count_iteration import groups_for_parser, preflight
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import Linked, load
from surface.compiler.parser import Parser
from surface.compiler.profiles import SourceProfile
from surface.tests.component import test_count_opaque_modules as oracle


class CountModuleAuthority(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        oracle.CountOpaqueModules.setUpClass()
        cls.interface = oracle.CountOpaqueModules.interface
        cls.cases = json.loads((oracle.PACKET / 'CASES.json').read_text())

    def linked(self):
        files = oracle.fixture(self.cases['accepted'][0], self.cases)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, source in files.items():
                (root / name).write_text(source)
            library = CoreLibrary.for_source(oracle.ROOT / 'core/std/owned_vector.vive', deepcopy(self.interface))
            with patch('surface.compiler.modules.Checked', wraps=Checked) as check:
                load(root / 'source.vive', library)
            return check.call_args.kwargs['parsed']

    def groups(self, parsed):
        return groups_for_parser(parsed.module, parsed.domains, parsed.functions, parsed)

    def refused(self, parsed):
        with self.assertRaises(Diagnostic) as caught:
            self.groups(parsed)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('partition every current declaration', caught.exception.message)

    def test_complete_linked_partition_rechecks_current_owner_mode(self):
        parsed = self.linked()
        self.assertTrue(preflight(self.groups(parsed), SourceProfile.READONLY_BYTES))
        # Declaration changes after the initial preflight cannot reuse approval.
        parsed.functions['bag.fill'].modes['numbers'] = 'take'
        with self.assertRaises(Diagnostic) as caught:
            preflight(self.groups(parsed), SourceProfile.READONLY_BYTES)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('retained-edit helper', caught.exception.message)

    def test_missing_overlapping_and_incomplete_partitions_refuse(self):
        for kind in ('empty', 'missing-module', 'omitted-function', 'overlap'):
            with self.subTest(kind=kind):
                parsed = self.linked()
                parts = parsed.count_authority
                if kind == 'empty':
                    parsed.count_authority = ()
                elif kind == 'missing-module':
                    parsed.count_authority = parts[:1]
                elif kind == 'omitted-function':
                    part = parts[-1]
                    parsed.count_authority = (*parts[:-1], replace(part,
                        functions=part.functions - {'bag.fill'}))
                else:
                    parsed.count_authority = (*parts, parts[-1])
                self.refused(parsed)

    def test_changed_declaration_table_requires_complete_partition(self):
        parsed = self.linked()
        parsed.functions['unrecorded'] = parsed.functions['run']
        self.refused(parsed)

    def test_unknown_alias_target_refuses(self):
        parsed = self.linked()
        first, *rest = parsed.count_authority
        parsed.count_authority = (replace(first, aliases=(('b', 'missing'),)), *rest)
        self.refused(parsed)

    def test_legacy_no_count_linked_parser_does_not_need_new_authority(self):
        parser = Parser('module plain; pub run()->Bool { return true; }')
        module, domains, functions = parser.parse()
        parsed = Linked(module, domains, functions, parser.sums, parser.resources, parser.sum_tokens)
        self.assertIsNone(preflight(self.groups(parsed), SourceProfile.READONLY_BYTES))


if __name__ == '__main__':
    unittest.main()
