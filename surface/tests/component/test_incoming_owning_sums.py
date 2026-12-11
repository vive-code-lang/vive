"""Prospective #435 Source profile cases; native/runtime qualification is separate."""
from contextlib import contextmanager
import json
from pathlib import Path
import re
import tempfile
import unittest

from surface.tests.fixtures.sources import load_fixture
from surface.tests.fixtures.writer import UNCERTAINTY, writer_interface
from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools import context

PACKET = Path(__file__).resolve().parents[1]/'modules/incoming-owning-sums'
contracts = load_fixture('public_owning_sources', PACKET.parent / 'public-owning-contracts/sources.py')
SOURCE = (PACKET/'candidate.vive').read_text()
CASES = json.loads((PACKET/'PROFILE-CASES.json').read_text())['rows']


def materialized(row):
    text = SOURCE
    if 'replace' in row:
        text = contracts.replace_once(text, *row['replace'])
    return text+row.get('append', '')


class IncomingOwningSums(unittest.TestCase):
    @contextmanager
    def checked(self, source=SOURCE, contract=contracts.CONTRACT):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            contracts.materialize(root, client=source, contract=contract)
            yield load(root/'client.vive', Provider.for_source(UNCERTAINTY/'provider.vive', writer_interface()))

    def test_private_profile_and_single_rename_are_admitted(self):
        for row in CASES:
            if row['expected'] != 'admit':
                continue
            with self.subTest(case=row['id']), self.checked(materialized(row)) as checked:
                fn = checked.functions['settle']
                self.assertEqual(fn['parameters'], [['report','writer_contract.WriteState'],
                                 ['gate','client.Guard'],['post','Bool']])
                self.assertEqual(fn['result'], {'Result':['writer_contract.DoneValue','writer_contract.Code']})
                self.assertEqual(fn['access'], {'report':'take'})
                self.assertEqual(checked.api('run')['functions']['run']['result'], 'client.Score')
                self.assertNotIn('resources', checked.api('run'))
                if row['id'] == 'single-rename-transfer':
                    self.assertEqual(checked.functions['move_once']['access'], {'report':'take'})

    def test_incoming_carrier_modes_and_custody(self):
        for row in CASES:
            if row['expected'] != 'refuse':
                continue
            # S-MODULE-016 separately promotes this formerly private-only case.
            if row['id'] == 'split-exit-without-stored-nominal':
                with self.checked(materialized(row)):
                    pass
                continue
            if row['id']=='public-carrier-helper':
                with self.checked(materialized(row)) as checked:
                    self.assertTrue(checked.api('settle')['functions']['settle']['surface_only'])
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(materialized(row)):
                    pass
            self.assertIn(caught.exception.code, row['codes'], str(caught.exception))

    def test_stored_nominal_and_selected_finalizers_keep_exact_identity(self):
        with self.checked() as checked:
            self.assertEqual({name:checked.observation['owner_types']['writer_contract.'+name]
                              for name in ('Clean','Dirty','Uncertain','WriteState')},
                             {'Clean':'Clean','Dirty':'Dirty','Uncertain':'Uncertain','WriteState':'WriteState'})
            selected = context.describe(checked, 'settle', dependencies=True)
            for owner,finalizer in contracts.FINALIZERS.items():
                self.assertEqual(selected['resources']['writer_contract.'+owner]['trap_finalizer'],
                                 'writer_contract.'+finalizer)
            for mode in ('inline','shared'):
                with self.subTest(mode=mode):
                    core,mappings = export(checked, 'run', calls=mode)
                    self.assertTrue(mappings)
                    for terminal in ('close_clean','discard_dirty','release_unknown'):
                        self.assertIn('call '+terminal+' ', core)
                    if mode == 'shared':
                        headers = [line for line in core.splitlines() if re.match(r'(?:private )?proc ', line)]
                        incoming = [line for line in headers if re.search(r'\b\w+:WriteState\b', line)]
                        self.assertEqual(len(incoming), 1)
                        carrier, = re.findall(r'\b(\w+):WriteState\b', incoming[0])
                        exits = incoming[0].split(' ok ',1)[1]
                        ok,err = exits.split(' err ',1)
                        self.assertNotIn(carrier, ok.split())
                        self.assertNotIn(carrier, err.split())

    def test_private_helper_has_no_native_owning_entry(self):
        with self.checked() as checked:
            for mode in ('inline','shared'):
                with self.subTest(mode=mode), self.assertRaises(Diagnostic) as caught:
                    export(checked, 'settle', calls=mode)
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_same_core_variant_does_not_merge_distinct_source_nominals(self):
        # A second checked public mapping has the same physical provider variant.
        # It confers no Source conversion between the two nominal contracts.
        contract = contracts.CONTRACT+"""
pub sum OtherState { Cleaned(Clean), DirtyLeft(Dirty,Code), NoReceipt(Uncertain,Code) }
pub other_outcome(take owner:Dirty)->OtherState = flush_outcome;
"""
        other = contracts.replace_once(SOURCE, 'w.flush_outcome(dirty)', 'w.other_outcome(dirty)')
        matched = contracts.replace_once(other, 'take report:w.WriteState', 'take report:w.OtherState')
        with self.checked(matched, contract) as checked:
            self.assertEqual(checked.observation['owner_types']['writer_contract.WriteState'], 'WriteState')
            self.assertEqual(checked.observation['owner_types']['writer_contract.OtherState'], 'WriteState')
            self.assertEqual(checked.functions['settle']['parameters'][0], ['report','writer_contract.OtherState'])
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(other, contract):
                pass
        self.assertEqual(caught.exception.code, 'S_TYPE')


if __name__ == '__main__':
    unittest.main()
