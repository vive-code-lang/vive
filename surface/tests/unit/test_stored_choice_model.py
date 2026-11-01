"""Frozen custody histories precede this oracle and any Surface lowering."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parents[1] / 'resources/stored-choice'
spec = importlib.util.spec_from_file_location('stored_choice_model', HERE / 'model.py')
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)
CORPUS = json.loads((HERE / 'cases.json').read_text())


def run(case, mutation=None):
    return model.execute(CORPUS['types'], CORPUS['roots'], case['profile'], case['steps'], mutation)


class StoredChoiceModel(unittest.TestCase):
    def test_frozen_intermediate_frames_and_final_settlement(self):
        self.assertEqual((len(CORPUS['cases']), sum(len(c['checkpoints']) for c in CORPUS['cases'])), (12, 27))
        for case in CORPUS['cases']:
            with self.subTest(case=case['id']):
                frames = run(case)
                for checkpoint in case['checkpoints']:
                    self.assertEqual(frames[checkpoint['after']], checkpoint['expected'])

    def test_misuses_refuse_without_partial_transfer_or_child_effects(self):
        self.assertEqual(len(CORPUS['rejections']), 13)
        for case in CORPUS['rejections']:
            with self.subTest(case=case['id']):
                machine = model.Machine(CORPUS['types'], CORPUS['roots'], case['profile'])
                for instruction in case['prefix']: machine.step(instruction)
                before = deepcopy(vars(machine))
                with self.assertRaises(model.Refusal) as error: machine.step(case['action'])
                self.assertEqual(error.exception.code, case['error'])
                self.assertEqual(vars(machine), before)

    def test_expectations_cannot_teach_or_repair_the_oracle(self):
        for case in CORPUS['cases']:
            poisoned = deepcopy(case)
            poisoned['checkpoints'] = [{'after': 0, 'expected': {'live': {}, 'last': 'invented'}}]
            self.assertEqual(run(poisoned), run(case))

    def test_nine_incorrect_policies_are_observable(self):
        detected = set()
        for mutation in model.Machine.MUTATIONS:
            for case in CORPUS['cases']:
                try:
                    frames = run(case, mutation)
                    if any(frames[c['after']] != c['expected'] for c in case['checkpoints']):
                        detected.add(mutation)
                except (AssertionError, model.Refusal):
                    detected.add(mutation)
            for case in CORPUS['rejections']:
                machine = model.Machine(CORPUS['types'], CORPUS['roots'], case['profile'], mutation)
                try:
                    for instruction in case['prefix']: machine.step(instruction)
                except (AssertionError, model.Refusal):
                    continue  # Invalid setup is not evidence for this misuse.
                try:
                    machine.step(case['action'])
                except model.Refusal as error:
                    if error.code != case['error']: detected.add(mutation)
                except AssertionError:
                    detected.add(mutation)
                else:
                    detected.add(mutation)
        self.assertEqual(detected, model.Machine.MUTATIONS)

    def test_invalid_type_graphs_do_not_create_owners(self):
        for edit in ({'Loop': {'arms': ['Loop', 'File']}}, {'Bad': {'arms': ['Missing', 'Heap']}}):
            with self.subTest(edit=edit), self.assertRaises(model.Refusal):
                model.Machine({**CORPUS['types'], **edit}, CORPUS['roots'], 'inline-model')

    def test_fault_is_terminal_and_identity_is_never_reissued(self):
        machine = model.Machine(CORPUS['types'], CORPUS['roots'], 'inline-model')
        machine.step(['acquire', 'a', 'Heap', 'once', 0])
        machine.step(['settle', 'a'])
        with self.assertRaisesRegex(model.Refusal, 'identity'):
            machine.step(['acquire', 'b', 'Heap', 'once', 1])
        machine.step(['call', 'fault', 'child', 1])
        with self.assertRaisesRegex(model.Refusal, 'terminal'):
            machine.step(['call', 'refuse'])


if __name__ == '__main__':
    unittest.main()
