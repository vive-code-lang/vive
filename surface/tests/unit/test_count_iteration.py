"""Native Source checks with frozen inputs and a synthetic provider."""
from importlib import import_module
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check
from surface.tests.structured_support import count_nodes, project


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/count-iteration'
NORMAL = 'readonly-bytes'


def source_group(files, library=None, profile=NORMAL):
    return project(files, library, profile)


def host_library():
    # Retained checked-schema shape as synthetic input, never a fresh Core query.
    fixture = import_module('surface.tests.component.test_ablation_main_receiver')
    return Provider.for_source(ROOT / 'surface/tests/host-ordering/algorithm/provider.vive', fixture.interface())


class CountIteration(unittest.TestCase):
    def refused(self, code, operation):
        with self.assertRaises(Diagnostic) as caught: operation()
        self.assertEqual(caught.exception.code, code)

    def test_control_profile_checks_ordinary_loops_and_refuses_count(self):
        source = 'module t; domain N=0..4; pub f(n:N)->N{while false {} return n;}'
        self.assertEqual(check(source).functions['f']['result'], 'N')
        self.refused('S_UNSUPPORTED', lambda: check(source.replace('while false', 'for i in 0..n')))

    def test_endpoint_uses_outer_index_and_writes_after_shadowing_are_local(self):
        source = ('module t; domain N=0..4; pub run(i:N)->N{value:N:=0;'
                  'for i in 0..i {value=i;if true {i:N:=0;i=i+1;}}return value;}')
        checked = check(source, source_profile=NORMAL)
        self.assertEqual(checked.functions['run']['parameters'], [['i', 'N']])
        loop, = count_nodes(checked)
        self.assertEqual(loop['bound']['name']['text'], 'i')
        self.assertEqual(loop['name']['text'], 'i')
        self.refused('S_CONTROL', lambda: check(source.replace('i:N:=0;', ''), source_profile=NORMAL))

    def test_count_index_and_endpoint_share_exact_inferred_domain(self):
        source = ('module t; domain N=0..4; domain Other=0..4;'
                  'f(n)->N{x:N:=0;for i in 0..n {x=i;}return x;} pub run()->N{return f(3);}')
        self.assertEqual(check(source, source_profile=NORMAL).functions['f']['parameters'], [['n', 'N']])
        self.refused('S_TYPE', lambda: check(source.replace('f(3)', 'f(Other(3))'), source_profile=NORMAL))

    def test_zero_trip_body_remains_checked(self):
        source = 'module t; domain Zero=0..0; pub run(n:Zero)->Bool{for i in 0..n {}return true;}'
        check(source, source_profile=NORMAL)
        self.refused('S_NAME', lambda: check(source.replace('{}', '{x:=missing();}'), source_profile=NORMAL))

    def test_frozen_main_and_while_full_selected_apis(self):
        packet = json.loads((PACKET / 'cases.json').read_text())
        for text in ((PACKET / 'program.vive').read_text(), packet['control']['text']):
            checked = check(text, source_profile=NORMAL)
            self.assertEqual(checked.api(), packet['public_contract']['full_legacy_API'])
            for entry, expected in packet['public_contract']['selected_legacy_APIs'].items():
                self.assertEqual(checked.api(entry), expected)

    def test_six_effective_additional_candidate_control_source_groups(self):
        packet = json.loads((PACKET / 'cases.json').read_text())
        correction = json.loads((PACKET / 'corrections.json').read_text())
        self.assertEqual(len(packet['additional_programs']), 6)
        for program in packet['additional_programs']:
            if program['id'] == correction['replace_program_id']:
                program = {**program, 'files': correction['files'], 'control_files': correction['control_files']}
            with self.subTest(program=program['id']):
                candidate = source_group(program['files']); control = source_group(program['control_files'])
                self.assertEqual(candidate.api(), control.api())
                self.assertEqual(candidate.api('run'), control.api('run'))
        for row in correction['division_admission_controls']:
            with self.subTest(division=row['id']):
                # Preserve the old operator-budget forecast; checked division
                # now composes with both existing endpoint forms.
                self.assertEqual(row['expected'], dict(status='rejected', code='S_UNSUPPORTED'))
                checked = source_group(row['files'])
                self.assertEqual(set(checked.api('run')['functions']), {'run'})

    def test_frozen_host_source_with_synthetic_checked_provider(self):
        host = json.loads((PACKET / 'cases.json').read_text())['host_diagnostic']
        candidate = source_group(host['files'], host_library())
        control = source_group(host['control_files'], host_library())
        self.assertEqual(candidate.api(), control.api())
        self.assertEqual(candidate.api('run'), control.api('run'))
        self.assertEqual({r['name'] for r in candidate.api()['hosts']}, {'Order', 'Condition'})
        self.assertEqual(count_nodes(candidate)[0]['bound']['name']['text'], 'n')

    def test_preserve35_packet_with_explicit_R1_provider_migration(self):
        packet = json.loads((PACKET / 'rejections.json').read_text())
        self.assertEqual(len(packet['cases']), 35)
        for row in packet['cases']:
            library = host_library() if 'host_path' in row.get('provider', {}) else None
            profile = 'control' if row.get('actor') else NORMAL
            with self.subTest(case=row['id']):
                code = row['expected']['code']
                if row['id'] in ('builtin-Bytes-unused-import', 'builtin-Words-unused-import',
                                 'lexical-shadow-does-not-hide-imported-builtin', 'zero-trip-recursion'):
                    source_group(row['files'], library, profile)
                    continue
                if row['id'] == 'builtin-Bytes-unused-helper':
                    adoption = json.loads((PACKET / 'bytes/adoption.json').read_text())
                    self.assertEqual(len(adoption['cases']), 1)
                    selected = adoption['cases'][0]
                    self.assertEqual(selected['id'], row['id'])
                    self.assertEqual(selected['historical'], row['expected'])
                    self.assertEqual(selected['normal'], {'status': 'checked'})
                    checked = source_group(row['files'], library, profile)
                    self.assertFalse(count_nodes(checked) and checked.observation['resources'])
                    self.assertEqual(checked.api('run')['profile'], 'scalar-0')
                    continue
                elif row['id'] == 'builtin-Words-unused-helper':
                    adoption = json.loads((PACKET / 'words/ADOPTION.json').read_text())
                    selected = next(c for c in adoption['adoptions'] if c.get('id') == row['id'])
                    self.assertEqual(selected['historical'], row['expected'])
                    self.assertEqual(selected['normal'], {'status': 'checked'})
                    source_group(row['files'], library, profile)
                    continue
                elif row['id'] == 'resource-composition':
                    # The original packet remains immutable. R1 intentionally
                    # admits this shape with a real provider (see its separate
                    # preregistered M1 contract); omitting that provider is still
                    # an invalid library binding, not an ownership witness.
                    self.assertEqual(code, 'S_RESOURCE')
                    code = 'S_LIBRARY'
                elif row['id'] == 'failure-scope-composition':
                    adoption = json.loads((ROOT / 'surface/tests/resources/count-iteration/scopes/adoption.json').read_text())
                    selected = next(c for c in adoption['cases'] if c['id'] == row['id'])
                    self.assertEqual(selected['historical'], row['expected'])
                    code = selected['R2_without_provider']['code']
                self.refused(code, lambda: source_group(row['files'], library, profile))

    def test_profile_preflight_precedes_projection_provider_expansion(self):
        text = ('module preflight; domain N=0..4; sum Read {Err,Ok(N)} '
                'core {missing_provider}->Read; '
                'pub run(n:N)->N {for i in 0..n {} return 0;}')
        self.refused('S_UNSUPPORTED', lambda: check(text, source_profile='control'))
        self.refused('S_UNSUPPORTED', lambda: source_group({'source.vive': text}, profile='control'))


if __name__ == '__main__': unittest.main()
