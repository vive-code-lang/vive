"""Frozen helper-window contracts; Source-only checks, runtime gates separate."""
from contextlib import contextmanager
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load, request
from surface.tests.component import test_word_span_windows as provider_tests
from surface.tools import context

ROOT = Path(os.environ['VIVE_SOURCE_ROOT']) if 'VIVE_SOURCE_ROOT' in os.environ else Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/word-spans/helpers'


def interface():
    result = provider_tests.interface()
    result['procedures'] = [proc for proc in result['procedures'] if proc['name'] in ('read_at', 'count_words')]
    return result


class WordSpanHelperWindows(unittest.TestCase):
    setUp = provider_tests.WordSpanWindows.setUp

    @classmethod
    def setUpClass(cls):
        cls.apis = json.loads((HERE / 'APIS.json').read_text())
        cls.adoption = json.loads((HERE / 'ADOPTION.json').read_text())

    @contextmanager
    def checked(self, files=None, *, provider=True, profile='readonly-bytes'):
        files = {'source.vive': (HERE / 'source.vive').read_text()} if files is None else files
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                target = root / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text)
            library = Provider.for_source(HERE / 'provider.vive', deepcopy(interface()), root) if provider else None
            yield load(root / 'source.vive', library, source_profile=profile)

    def test_nine_exact_APIs_and_existing_copyable_input_output_widths(self):
        self.assertEqual(len(self.apis['entries']), 9)
        with self.checked() as value:
            for entry, expected in self.apis['entries'].items():
                with self.subTest(entry=entry):
                    self.assertEqual(value.api(entry), expected)
                    self.assertEqual(value.functions[entry]['parameters'][0][1], 'Words')
                    self.assertEqual(value.functions[entry]['access'], {'input': 'view'})
            self.assertEqual(value.functions['wide_window']['result_width'], 4)
            self.assertEqual(value.functions['wide_window']['parameter_widths'][3], 4)
            self.assertEqual(value.functions['reuse_parent']['result_width'], 3)
            for name in ['read_at', 'count_words']:
                self.assertEqual(value.functions[name]['parameters'][0], ['words', 'Words'])
                self.assertEqual(value.functions[name]['access'], {'words': 'view'})

    def test_affected_routes_have_retained_frames_and_both_child_cleanup_edges(self):
        with self.checked() as value:
            for entry in set(self.apis['entries']) - {'whole_control'}:
                for route in ['inline', 'shared']:
                    with self.subTest(entry=entry, route=route):
                        core, mapping = export(value, entry, calls=route)
                        frames = re.findall(r'^private proc (surface_span_frame_\w+) in ([^\n]+)\n(.*?)^end$',
                                            core, re.MULTILINE | re.DOTALL)
                        self.assertTrue(frames)
                        self.assertIsNone(re.search(r'^\s*call .*\[', core, re.MULTILINE))
                        for name, header, body in frames:
                            formals, edges = header.split(' ok ', 1)
                            good, bad = edges.split(' err ', 1)
                            names = [formal.split(':')[0] for formal in formals.split()]
                            self.assertNotIn('?', formals)
                            self.assertEqual(good.split(), names)
                            self.assertEqual(bad.split(), names)
                            opening, = [line.split() for line in body.splitlines() if line.strip().startswith('span.open ')]
                            child = opening[1]
                            self.assertEqual(body.count('drop ' + child), 2)
                            self.assertIn('drop ' + child + '\n  return ok', body)
                            self.assertIn('drop ' + child + '\n  return err', body)
                            self.assertNotIn('drop ' + child, body.split(opening[-1] + ':', 1)[1])
                            self.assertFalse(any(line.strip().startswith(('set ', 'eq ', 'le ')) for line in body.splitlines()))
                        self.assertTrue(mapping)
                        self.assertTrue(all(1 <= item['core_line'] <= len(core.splitlines()) for item in mapping))

    def test_context_keeps_nested_parent_and_copyable_helper_signatures(self):
        with self.checked() as value:
            nested = context.describe(value, 'nested', dependencies=True)['functions']
            self.assertEqual(nested['nested_helper']['parameters'],
                             [['words', 'Words', 'view'], ['inner_first', 'Index'], ['inner_last', 'Index'], ['index', 'Index']])
            reuse = context.describe(value, 'reuse_parent', dependencies=True)['functions']
            self.assertEqual(set(reuse), {'reuse_parent', 'choose', 'length', 'count_words'})
            self.assertEqual(reuse['choose']['parameters'][0], ['words', 'Words', 'view'])
            wide = context.describe(value, 'wide_window', dependencies=True)['functions']
            self.assertEqual(wide['echo']['parameters'], [['words', 'Words', 'view'], ['payload', 'Packet']])
            self.assertEqual(wide['echo']['result'], 'Packet')

    def test_exact_historical_adoption_provider_free_helper_and_whole_root(self):
        old = json.loads((HERE.parent / 'source-cases.json').read_text())
        original = next(row for row in old['cases'] if row['id'] == 'window-on-Words')
        self.assertEqual(self.adoption['original_case'], original)
        self.assertEqual(original['candidate'], {'status': 'rejected', 'code': 'S_VIEW'})
        with self.checked(original['files'], provider=False) as value:
            self.assertEqual(value.api('run'), self.apis['control_entries']['historical'])
        with self.checked({'source.vive': (HERE / 'source-only.vive').read_text()}, provider=False) as value:
            self.assertEqual(value.api('run'), self.apis['control_entries']['source_only'])
            core, _ = export(value, 'run')
            self.assertIn('span.open ', core)
            self.assertNotIn('import ', core)
        with self.checked() as value:
            for core, _ in [export(value, 'whole_control'), export(value, 'whole_control', calls='shared')]:
                self.assertNotIn('span.open ', core)

    def test_eight_exclusions_and_raw_profile_keep_their_boundaries(self):
        refused = json.loads((HERE / 'REFUSALS.json').read_text())['cases']
        self.assertEqual(len(refused), 8)
        for row in refused:
            files = row.get('files', {'source.vive': row.get('source', '')})
            if row['id'] == 'F08-unused-Bytes-mixture':
                with self.checked(files): pass
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(files):
                    pass
            self.assertEqual(caught.exception.code, row['expected'])
        with self.assertRaises(Diagnostic):
            with self.checked(profile='control'):
                pass

    def test_graph_rechecks_visibility_imports_and_projections_for_helper_windows(self):
        source = (HERE / 'source.vive').read_text()
        for label, changed in [
            ('private entry', source.replace('pub wide_window(', 'wide_window(')),
            ('unknown module', source.replace('module word_helper_windows;', 'module word_helper_windows; import absent;')),
            ('undeclared projection', source + '\ncore {missing}->Bool;'),
        ]:
            with self.subTest(case=label), self.assertRaises(Diagnostic):
                with self.checked({'source.vive': changed}) as value:
                    value.api('wide_window')

    def test_helper_window_replay_uses_current_declarations(self):
        source = (HERE / 'source.vive').read_text()
        with self.checked() as original:
            self.assertEqual(request('api', **original.fields, source=source, entry='wide_window'),
                             self.apis['entries']['wide_window'])
            for changed in [
                'module word_helper_windows;',
                source.replace('echo(view words:', 'former_echo(view words:'),
                source + '\necho()->Bool {return true;}',
                source.replace('return echo(', 'return unwritten.echo('),
            ]:
                with self.subTest(change=changed[:80]), self.assertRaises(Diagnostic):
                    request('emit-core-export', **original.fields, source=changed, entry='wide_window')

    def test_repeated_windows_share_a_frame_without_shadowing_the_provider(self):
        source = (HERE / 'source.vive').read_text().replace(
            'return length(input[first..last]);',
            'a:=length(input[first..last]); return a+length(input[first..last]);')
        metadata = interface()
        metadata['procedures'].append(dict(metadata['procedures'][0], name='surface_span_frame_1'))
        provider = Provider.for_source(HERE / 'provider.vive', metadata)
        program = load(HERE / 'source.vive', provider, source=source)
        core, _ = export(program, 'scalar_window', calls='shared')
        frames = re.findall(r'^private proc (surface_span_frame_\w+)', core, re.MULTILINE)
        self.assertEqual(len(frames), 1)
        self.assertNotEqual(frames[0], 'surface_span_frame_1')
        self.assertEqual(core.count('call ' + frames[0] + ' '), 2)

    def test_window_export_respects_frame_and_aggregate_budgets(self):
        # A call tree keeps each authored procedure short while exposing many
        # distinct window targets to one shared export.
        source = ['module many_frames;', 'pub domain N=0..65535;',
                  'pub sum Read {Err,Ok(N)}', 'read_at(view words:Words,index:N)->Read;']
        for i in range(128):
            source.append(f'w{i}(view words:Words)->N {{return {i};}}')
        for i in range(16):
            calls = '+'.join(f'w{j}(words[0..1])' for j in range(i*8, (i+1)*8))
            source.append(f'g{i}(view words:Words)->N {{return {calls};}}')
        total = '+'.join(f'g{i}(words)' for i in range(16))
        source.append(f'pub run(view words:Words)->N {{return {total};}}')
        with self.checked({'source.vive': '\n'.join(source)}) as program:
            with self.assertRaises(Diagnostic) as caught:
                export(program, 'run', calls='shared')
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        self.assertIn('128', caught.exception.message)

    def test_wide_helper_window_cannot_overrun_the_slot_budget(self):
        parameters = ','.join(f'x{i}:N' for i in range(253))
        arguments = ','.join('0' for _ in range(253))
        source = ('module wide; pub domain N=0..1; '
                  f'helper(view words:Words,{parameters})->N {{return x0;}} '
                  f'pub run(view words:Words)->N {{return helper(words[0..1],{arguments});}}')
        with self.checked({'source.vive': source}, provider=False) as program:
            with self.assertRaises(Diagnostic) as caught:
                export(program, 'run', calls='shared')
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        self.assertIn('slot', caught.exception.message)

    def test_total_emitted_lines_include_window_helpers(self):
        client = ['module client; import left; import right; import types;']
        files = {'types.vive': 'module types; pub domain N=0..65535;'}
        for name in ('left', 'right'):
            library = [f'module {name}; import types;']
            expression = 'n' + '+1' * 60
            for i in range(28):
                library.append(f'pub h{i}(view words:Words,n:types.N)->types.N {{return {expression};}}')
            files[name + '.vive'] = '\n'.join(library)
            for i in range(4):
                calls = '+'.join(f'{name}.h{j}(words[0..1],0)' for j in range(i*7, (i+1)*7))
                client.append(f'{name}{i}(view words:Words)->types.N {{return {calls};}}')
        total = '+'.join(f'{name}{i}(words)' for name in ('left', 'right') for i in range(4))
        client.append(f'pub run(view words:Words)->types.N {{return {total};}}')
        files['source.vive'] = '\n'.join(client)
        with self.checked(files, provider=False) as program:
            with self.assertRaises(Diagnostic) as caught:
                export(program, 'run', calls='shared')
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        self.assertIn('8192', caught.exception.message)


if __name__ == '__main__':
    unittest.main()
