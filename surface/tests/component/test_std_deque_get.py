"""Copied word lookup observes wrapped deques without exporting loans."""
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/stdlib/deque-get'
OLD = ROOT/'surface/tests/stdlib/deque'
LIBRARY = ROOT/'surface/std/deque.vive'
CORE = ROOT/'core/std/deque_into_iter.vive'


class StandardDequeGet(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-deque-get-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    @contextmanager
    def tree(self, treatment):
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET/treatment/'std', root/'std')
            shutil.copy2(PACKET/treatment/'application.vive', root/'application.vive')
            yield root

    def test_exact_public_get_preserves_prior_APIs_and_uses_genuine_resident_plan(self):
        # The facade grows additively (reserve and the later members land
        # after this packet froze), so the historical byte-equality check is
        # now a frozen-API comparison: the candidate's original members keep
        # their exact contracts and the additions are pinned in their own
        # slice tests.
        frozen = load(PACKET/'candidate/std/deque.vive', self.library)
        checked = load(LIBRARY, self.library)
        original = load(OLD/'std/deque.vive', self.library)
        self.assertEqual(set(frozen.api()['functions']),
                         set(original.api()['functions']) | {'get'})
        for name in frozen.api()['functions']:
            self.assertEqual(checked.api(name), frozen.api(name))
        for name in original.api()['functions']:
            self.assertEqual(checked.api(name), original.api(name))
        self.assertEqual(checked.observation['providers']['deque_word'],
                         frozen.observation['providers']['deque_word'])
        api = checked.api('get')
        self.assertEqual(api['functions']['get']['parameters'],
                         [['deq', 'std.deque.Deque'], ['index', 'std.deque.Count']])
        self.assertEqual(api['functions']['get']['access'], {'deq': 'view'})
        self.assertEqual(api['functions']['get']['result'],
                         {'Result': ['std.deque.Value', 'std.deque.Empty']})
        self.assertTrue(api['functions']['get']['surface_only'])
        self.assertEqual(api['resources'], ['std.deque.Deque'])
        self.assertNotIn('deque_word', checked.api()['functions'])
        self.assertNotIn('get', checked.observation['providers'])
        plan = checked.observation['providers']['deque_word']
        self.assertEqual(plan['callee'], 'deque_get<word>')
        self.assertEqual(plan['inputs'], [0,1])
        self.assertEqual(plan['ownerViews'], [0])
        self.assertEqual(plan['resident'], {'role': 'std.deque.DequeWord', 'parentInput': 0,
                                          'reference': 0, 'output': 2})
        self.assertEqual(plan['ok'], {'outputs': [2], 'singleton': None})
        self.assertEqual(plan['err'], {'outputs': [], 'singleton': 0})
        with self.assertRaises(Diagnostic) as caught:
            export(checked, 'get')
        self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_reused_ring_histories_and_post_read_mutation_emit_both_Core_modes(self):
        current = json.loads((PACKET/'CASES.json').read_text())
        original = json.loads((OLD/'CASES.json').read_text())
        self.assertEqual(current['cases'], original['cases'])
        self.assertEqual(len(current['cases']), 8)
        self.assertEqual((PACKET/'control/application.vive').read_bytes(),
                         (PACKET/'candidate/application.vive').read_bytes())
        expected = None
        for treatment in ('control', 'candidate'):
            with self.tree(treatment) as root:
                checked = load(root/'application.vive', self.library)
                if expected is None: expected = checked.api('run')
                else: self.assertEqual(checked.api('run'), expected)
                for mode in ('inline', 'shared'):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call deque_get<word> ', core)
                    self.assertIn('ref.word ', core)
                    target = self.directory/(treatment+'-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)

    def test_actual_checked_borrow_frame_is_fresh_success_only_and_retains_exact_parent(self):
        # provider() actually Core-checks owned_deque then snapshots it.
        raw = next(p for p in self.library.interface['procedures'] if p['name'] == 'deque_get')
        self.assertEqual(raw['params'], ['T'])
        self.assertEqual([f['name'] for f in raw['formals']], ['deq', 'index', 'item'])
        checked = load(LIBRARY, self.library)
        plan = checked.observation['providers']['deque_word']
        reference, index, item = plan['formals']
        self.assertEqual(reference['ty'], {'kind': 'ref', 'element': {
            'kind': 'nominal', 'name': 'Deque', 'arguments': [{'kind': 'word'}]}})
        self.assertEqual(index['ty'], {'kind': 'word'})
        for formal in (reference, index):
            self.assertTrue(formal['entry'] and formal['ok'] and formal['err'])
            self.assertIsNone(formal['loanFrom'])
            self.assertIsNone(formal['loanFromAny'])
            self.assertIsNone(formal['pairedFrom'])
        self.assertEqual(item['ty'], {'kind': 'ref', 'element': {'kind': 'word'}})
        self.assertFalse(item['entry'])
        self.assertTrue(item['ok'])
        self.assertFalse(item['err'])
        self.assertEqual(item['loanFrom'], 'deq')
        self.assertIsNone(item['loanFromAny'])
        self.assertIsNone(item['pairedFrom'])
        self.assertNotIn('std.deque.DequeWord', checked.observation['owner_types'])
        original = load(OLD/'std/deque.vive', self.library)
        for name, prior in original.observation['providers'].items():
            self.assertNotIn('resident', prior)
            self.assertEqual(checked.observation['providers'][name], prior)
