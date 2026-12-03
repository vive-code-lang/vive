"""Require exact source anchors without assuming Core's specialized spelling."""
from copy import deepcopy
from importlib import import_module
import unittest

controls = import_module('surface.tests.libraries.multi-output.admission.fault_controls')
FAMILY = {'provider': 'private proc interrupt in - ok - err -\n  fault\nend\nproc deliver in - ok - err -\n  fault\nend\n'}
SITES = [dict(source_procedure='interrupt', procedure='__vive_proc_2', location='$PROVIDER:2'),
         dict(source_procedure='deliver', procedure='__vive_proc_1', location='$PROVIDER:5')]


class WordFaultSymbols(unittest.TestCase):
    def test_complete_anchors_preserve_exact_reference_message_and_frozen_intent(self):
        controls.validate_fault_sites(FAMILY, SITES, '$PROVIDER')
        case = dict(inputs=[3], ok=False, words=[], fault={'procedure': 'interrupt', 'line': 2})
        observed = controls.reference_answer(case, '$PROVIDER', SITES)
        self.assertEqual(observed, dict(inputs=[3], ok=False, words=[],
            fault="$PROVIDER:2: fault in procedure 'interrupt'"))
        self.assertEqual(case['fault'], {'procedure': 'interrupt', 'line': 2})

    def test_worker_spelling_is_selected_by_recorded_format(self):
        case = dict(inputs=[3], ok=False, words=[], fault={'procedure': 'interrupt', 'line': 2})
        diagnostic = controls.recorded_diagnostic({'fault_diagnostic': 'fault in procedure'})
        observed = controls.reference_answer(case, '$PROVIDER', SITES, diagnostic)
        self.assertEqual(observed['fault'], "$PROVIDER:2: fault in procedure '__vive_proc_2'")

    def test_missing_wrong_or_duplicated_source_anchor_is_rejected(self):
        for defect in ('missing', 'wrong-line', 'wrong-source', 'duplicate'):
            sites = deepcopy(SITES)
            if defect == 'missing':
                sites.pop()
            elif defect == 'wrong-line':
                sites[0]['location'] = '$PROVIDER:5'
            elif defect == 'wrong-source':
                sites[0]['source_procedure'] = 'deliver'
            else:
                sites.append(deepcopy(sites[0]))
            with self.subTest(defect=defect), self.assertRaises(AssertionError):
                controls.validate_fault_sites(FAMILY, sites, '$PROVIDER')

    def test_guard_trap_does_not_acquire_a_core_fault(self):
        case = dict(inputs=[10], ok=False, words=[], fault=None)
        self.assertIsNone(controls.reference_answer(case, '$PROVIDER', SITES)['fault'])


if __name__ == '__main__':
    unittest.main()
