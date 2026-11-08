# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent refusal expectations, frozen before the production adapter.

All headers, module names and policies below are synthetic component inputs,
never selected runtime/installation approval. No Source compiler, fixture oracle,
worker, helper, query or capture participates in these expectations.

Pre-code cases: selected L17/L18/L37 payloads; invalid/absent policy; full typed
headers; closed diagnostics/results; rc2 separation; 16KiB and strict JSON;
copy isolation and success separation. Root owns implementation and execution.
"""
from copy import deepcopy
import json
import unittest

from surface.tools import custody_observation as observation


CONFIGURED = [f'surface.compiler.component_{i:02}' for i in range(43)]
L17, L18, L37 = CONFIGURED[:17], CONFIGURED[:18], CONFIGURED[:37]
HEADER = dict(status='ok', installation='a'*40, configured_members=43,
    runtime=dict(implementation='synthetic-component', version=[3, 12, 7],
                 flags=dict(isolated=1, optimize=0, safe_path=True)),
    loaded_members=L37)
SOURCE = dict(status='source-rejected', core_admission='not-run',
    diagnostic=dict(code='S_NAME', message='unbound name missing_code',
                    line=20, column=45, source='unused/helpers.vive'))
PROVIDER = dict(status='provider-rejected', reason='provider-rejected',
                core_admission='not-run')
UNAVAILABLE = dict(status='unavailable', reason='query-session', core_admission='not-run')


def wire(value):
    return json.dumps(value, ensure_ascii=False, separators=(',', ':'),
                      allow_nan=False).encode('utf-8')+b'\n'


class CustodyRefusals(unittest.TestCase):
    def capsule(self, result=None, loaded=None):
        result = deepcopy(UNAVAILABLE if result is None else result)
        header = deepcopy(HEADER)
        header['loaded_members'] = deepcopy(L17 if loaded is None else loaded)
        args = dict(expected_header=deepcopy(HEADER),
            allowed_loaded_sets=[deepcopy(L17), deepcopy(L18), deepcopy(L37)],
            configured_members=deepcopy(CONFIGURED), returncode=0, stderr=b'')
        return args, {**header, 'result':result}

    def receive(self, args, raw):
        return observation.receive_refusal(**args, stdout=raw)

    def reject(self, args, raw, reason):
        # Each refusal is bracketed by an unchanged independent valid capsule.
        good_args, good = self.capsule()
        self.assertEqual(self.receive(good_args, wire(good)), UNAVAILABLE)
        with self.assertRaises(observation.ObservationError) as caught:
            self.receive(args, raw)
        self.assertEqual(caught.exception.reason, reason)
        self.assertEqual(self.receive(good_args, wire(good)), UNAVAILABLE)

    def test_selected_stages_preserve_distinct_payloads_and_unused_source(self):
        for result, loaded in ((UNAVAILABLE, L17), (PROVIDER, L17), (SOURCE, L37),
                ({**UNAVAILABLE, 'reason':'profile'}, L37),
                ({**SOURCE, 'diagnostic':dict(code='S_PARSE', message='expected identifier',
                    line=1, column=8, source='entry.vive')}, L18),
                ({**UNAVAILABLE, 'reason':'future-opaque-cause'}, L18)):
            with self.subTest(result=result, stage=len(loaded)):
                args, value = self.capsule(result, loaded)
                self.assertEqual(self.receive(args, wire(value)), result)
        # Diagnostic strings are preserved, not rewritten into a selected body.
        for diagnostic in (dict(code='', message='', line=1, column=1),
                dict(code='S_NAME', message='détail\nsecond line', line=9, column=2, source='')):
            result = {**SOURCE, 'diagnostic':diagnostic}
            args, value = self.capsule(result, L18)
            self.assertEqual(self.receive(args, wire(value)), result)

    def test_list_and_tuple_policies_select_exact_lists_without_mutation(self):
        args, value = self.capsule(SOURCE, L37)
        args['allowed_loaded_sets'] = (tuple(L17), list(L18), tuple(L37))
        before = deepcopy(args)
        self.assertEqual(self.receive(args, wire(value)), SOURCE)
        self.assertEqual(args, before)
        args['allowed_loaded_sets'] = [tuple(L18)]
        self.reject(args, wire(value), 'header')

    def test_absent_empty_and_malformed_policy_is_never_inferred(self):
        args, value = self.capsule()
        missing = dict(args); missing.pop('allowed_loaded_sets')
        with self.assertRaises(TypeError):
            self.receive(missing, wire(value))
        for policy in (None, [], (), True, 'L17', [()], [L17, L17],
                [list(reversed(L17))], [L17+[L17[-1]]],
                [[*L17, 'surface.compiler.unknown']], [[1]], [{*L17}]):
            with self.subTest(policy=policy):
                self.reject({**args, 'allowed_loaded_sets':policy}, wire(value), 'refusal-loaded-policy')

    def test_configured_policy_requires_complete_sorted_unique_forty_three(self):
        args, value = self.capsule()
        for members in (None, CONFIGURED[:-1], CONFIGURED+['surface.compiler.zz_extra'],
                list(reversed(CONFIGURED)), CONFIGURED[:-1]+[CONFIGURED[-2]],
                CONFIGURED[:-1]+[True], CONFIGURED[:-1]+[''], set(CONFIGURED)):
            with self.subTest(members=members):
                self.reject({**args, 'configured_members':members}, wire(value), 'refusal-loaded-policy')

    def test_complete_typed_header_and_exact_received_loaded_list(self):
        args, good = self.capsule()
        changes = [lambda w:w.update(installation='b'*40),
            lambda w:w.update(configured_members=True), lambda w:w.update(configured_members=42),
            lambda w:w['runtime']['flags'].update(isolated=True),
            lambda w:w['runtime'].update(extra='ignored?'), lambda w:w.pop('runtime'),
            lambda w:w.update(status='unavailable'), lambda w:w.update(extra='leak'),
            lambda w:w.update(loaded_members=L17[:-1]),
            lambda w:w.update(loaded_members=list(reversed(L17))),
            lambda w:w.update(loaded_members=L17+[L17[-1]]),
            lambda w:w.update(loaded_members=L17+['surface.compiler.unknown']),
            lambda w:w.update(loaded_members=CONFIGURED)]
        for change in changes:
            value = deepcopy(good); change(value)
            self.reject(args, wire(value), 'header')
        invalid_expected = deepcopy(args); invalid_expected['expected_header']['result'] = {}
        self.reject(invalid_expected, wire(good), 'header')

    def test_closed_diagnostic_schema_and_true_positive_positions(self):
        args, good = self.capsule(SOURCE, L37)
        changes = [lambda d:d.pop('code'), lambda d:d.update(extra='leak'),
            lambda d:d.update(code=9), lambda d:d.update(message=None),
            lambda d:d.update(line=0), lambda d:d.update(line=True),
            lambda d:d.update(column=-1), lambda d:d.update(column=False),
            lambda d:d.update(source=None), lambda d:d.update(source=['entry.vive'])]
        for change in changes:
            value = deepcopy(good); change(value['result']['diagnostic'])
            self.reject(args, wire(value), 'refusal')
        without_source = deepcopy(good); without_source['result']['diagnostic'].pop('source')
        result = self.receive(args, wire(without_source))
        self.assertEqual(result, without_source['result'])
        self.assertNotIn('source', result['diagnostic'])

    def test_only_three_closed_result_shapes_and_no_partial_evidence(self):
        for result in (SOURCE, PROVIDER, UNAVAILABLE):
            args, good = self.capsule(result)
            for key, extra in [('facts', {}), ('dependencies', {}), ('public_basis', False),
                    ('query_admission', 'checked-provider-observations'), ('extra', None)]:
                value = deepcopy(good); value['result'][key] = extra
                self.reject(args, wire(value), 'refusal')
            value = deepcopy(good); value['result']['core_admission'] = 'passed'
            self.reject(args, wire(value), 'refusal')
        for result in ({**SOURCE, 'reason':'source-rejected'},
                {**PROVIDER, 'reason':'query-exit'}, {**UNAVAILABLE, 'reason':''},
                {**UNAVAILABLE, 'reason':True}, {**UNAVAILABLE, 'status':'future-status'},
                dict(status='unavailable', reason='profile'), None, [], True):
            args, value = self.capsule(); value['result'] = result
            self.reject(args, wire(value), 'refusal')

    def test_process_types_and_unwrapped_rc_two_never_enter_refusal_api(self):
        args, value = self.capsule()
        for change in (dict(returncode=True), dict(returncode=False), dict(returncode=1),
                dict(returncode=2), dict(returncode=-9), dict(returncode=0.0),
                dict(stderr=''), dict(stderr=bytearray()), dict(stderr=b'error')):
            self.reject({**args, **change}, wire(value), 'process-result')
        bootstrap = wire(dict(status='unavailable', reason='reply-budget'))
        self.reject({**args, 'returncode':2}, bootstrap, 'process-result')
        self.reject(args, bootstrap, 'header')

    def test_complete_wire_exact_cap_and_overflow_before_json(self):
        args, value = self.capsule()
        raw = wire(value)
        self.assertLess(len(raw), 16384)
        boundary = raw[:-1]+b' '*(16384-len(raw))+b'\n'
        self.assertEqual(len(boundary), 16384)
        self.assertEqual(self.receive(args, boundary), UNAVAILABLE)
        self.assertEqual(self.receive(args, b'\t '+raw), UNAVAILABLE)
        self.reject(args, boundary[:-1]+b' \n', 'wire-budget')
        self.reject(args, b'\xff'*16385, 'wire-budget')
        for bad in (bytearray(raw), raw.decode('utf-8'), None):
            self.reject(args, bad, 'wire-budget')

    def test_strict_json_and_one_final_lf(self):
        args, value = self.capsule(); raw = wire(value)
        for bad in (raw[:-1], raw+b'\n', b'\n'+raw, b''):
            self.reject(args, bad, 'wire-framing')
        bad_json = [b'\xff\n', b'{\n', raw[:-1]+b' {}\n',
            raw.replace(b'"status":"ok"', b'"status":"ok","status":"ok"'),
            raw.replace(b'"configured_members":43', b'"configured_members":43.0'),
            raw.replace(b'"configured_members":43', b'"configured_members":NaN'),
            raw.replace(b'"configured_members":43', b'"configured_members":Infinity'),
            raw.replace(b'"reason":"query-session"', b'"reason":"\\ud800"')]
        for bad in bad_json:
            self.assertNotEqual(bad, raw)
            self.reject(args, bad, 'json-profile')
        for primitive in (None, [], True, 0):
            self.reject(args, wire(primitive), 'header')

    def test_returned_payload_is_fresh_and_does_not_mutate_expectations(self):
        args, value = self.capsule(SOURCE, L37)
        expected_args = deepcopy(args); expected_value = deepcopy(value); raw = wire(value)
        first = self.receive(args, raw)
        self.assertEqual(first, SOURCE); self.assertIsNot(first, value['result'])
        first['diagnostic']['message'] = 'changed by consumer'; first['extra'] = 'not retained'
        second = self.receive(args, raw)
        self.assertEqual(second, SOURCE)
        self.assertIsNot(first['diagnostic'], second['diagnostic'])
        self.assertEqual(args, expected_args); self.assertEqual(value, expected_value)
        self.assertEqual(set(second), {'status', 'diagnostic', 'core_admission'})

    def test_collected_or_half_collected_success_cannot_be_a_refusal(self):
        args, value = self.capsule(loaded=L37)
        for result in (dict(status='collected-internal-captured-bridge', facts={}, dependencies={},
                query_admission='checked-provider-observations', core_admission='not-run', public_basis=False),
                dict(status='source-rejected', diagnostic=deepcopy(SOURCE['diagnostic']),
                     core_admission='not-run', facts={})):
            value['result'] = result
            self.reject(args, wire(value), 'refusal')


if __name__ == '__main__':
    unittest.main()
