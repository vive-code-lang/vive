"""Original and reconstructed readonly word-window graph authority."""
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'libraries/word-spans/module-dag'


class WordModuleDAG(unittest.TestCase):
    @contextmanager
    def project(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in HERE.glob('*.vive'):
                shutil.copy2(path, root / path.name)
            yield root, root / 'source.vive'

    def capture(self, source):
        saved = {}
        def receive(*args, **kwargs):
            saved['parsed'] = deepcopy(kwargs['parsed'])
            saved['profile'] = kwargs.get('source_profile')
            return Checked(*args, **kwargs)
        with patch('surface.compiler.modules.Checked', side_effect=receive):
            value = load(source)
        return value, saved

    def test_shared_diamond_and_domain_leaf_emit_both_normal_routes(self):
        with self.project() as (_, source):
            checked = load(source)
            self.assertEqual(set(checked.api()['functions']), {'pick', 'total', 'small', 'reuse'})
            self.assertNotIn('types.Unused', checked.api('pick')['domains'])
            for entry in ['pick', 'total', 'small', 'reuse']:
                for shared in [False, True]:
                    text, mapping = emit_shared(checked, entry) if shared else Emitter(checked).program_export(entry)
                    self.assertTrue(text)
                    self.assertTrue(mapping)

    def test_unused_prototype_forwarding_and_mixed_carriers_stay_excluded(self):
        additions = [
            ('types.vive', 'unused()->Word;'),
            ('types.vive', 'unused(view input:Bytes)->Word {return Word(0);}'),
            ('types.vive', 'unused(view input:host Order)->Word {return Word(0);}'),
            ('types.vive', 'record Hidden {value:Word;}'),
            ('types.vive', 'unused()->Word {for i in 0..Word(1) {} return Word(0);}'),
            ('left.vive', 'pub alias=cell.pick();'),
        ]
        for file, addition in additions:
            with self.subTest(addition=addition), self.project() as (root, source):
                path = root / file
                path.write_text(path.read_text()+'\n'+addition+'\n')
                with self.assertRaises(Diagnostic) as caught:
                    load(source)
                self.assertEqual(caught.exception.code, 'S_VIEW')

    def test_edit_access_raw_profile_and_private_domains_do_not_gain_admission(self):
        with self.project() as (_, source), self.assertRaises(Diagnostic):
            load(source, source_profile=SourceProfile.CONTROL)
        with self.project() as (root, source):
            path = root / 'cell.vive'
            path.write_text(path.read_text().replace('view input', 'edit input'))
            with self.assertRaises(Diagnostic) as caught:
                load(source)
            self.assertEqual(caught.exception.code, 'S_VIEW')
        with self.project() as (root, source):
            path = root / 'types.vive'
            path.write_text(path.read_text().replace('pub domain Index', 'domain Index'))
            with self.assertRaises(Diagnostic) as caught:
                load(source)
            self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_scalar_only_public_root_cannot_borrow_private_word_authority(self):
        with self.project() as (_, source):
            source.write_text(source.read_text().replace('pub ', '')+
                '\npub run()->t.Index {return t.Index(0);}')
            with self.assertRaises(Diagnostic) as caught:
                load(source)
            self.assertEqual(caught.exception.code, 'S_VIEW')

    def test_actual_Linked_partitions_reject_poisoning_without_count_markers(self):
        with self.project() as (_, source):
            checked, saved = self.capture(source)
        parsed = saved['parsed']
        parts = parsed.count_authority
        replay = Checked('', parsed=deepcopy(parsed), source_profile=saved['profile'])
        self.assertEqual(replay.api('pick'), checked.api('pick'))
        variants = [parts[:-1], (*parts, parts[0]),
            tuple(replace(p, aliases=(('absent', 'absent'),)) if p.module == 'word_diamond' else p for p in parts),
            tuple(replace(p, aliases=(('same', 'left'), ('same', 'right'))) if p.module == 'word_diamond' else p for p in parts),
            tuple(replace(p, public=p.public | frozenset({'ghost'})) if p.module == 'cell' else p for p in parts),
            tuple(replace(p, aliases=(('again', 'word_diamond'),)) if p.module == 'types' else p for p in parts)]
        edges = {'word_diamond': (('t', 'types'),), 'types': (),
                 'left': (('r', 'right'),), 'right': (('c', 'cell'),), 'cell': (('l', 'left'),)}
        variants.append(tuple(replace(p, aliases=edges[p.module]) for p in parts))
        for authority in variants:
            altered = deepcopy(parsed)
            altered.count_authority = authority
            altered.dag_approved = True
            with self.subTest(authority=authority), self.assertRaises(Diagnostic):
                Checked('', parsed=altered, source_profile=saved['profile'])

    def test_shared_target_alias_preserves_canonical_API(self):
        with self.project() as (_, source):
            before = load(source).api('pick')
            source.write_text(source.read_text().replace('import left;', 'import left; import left as again;')
                .replace('return left.pick(', 'return again.pick('))
            self.assertEqual(load(source).api('pick'), before)

    def test_existing_module_and_reconstructed_depth_limits_remain(self):
        for count in [17, 31, 32]:
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                for i in range(count):
                    (root / f'leaf{i}.vive').write_text(f'module leaf{i}; pub domain N=0..1;')
                source = root / 'source.vive'
                source.write_text('module root; '+''.join(f'import leaf{i}; ' for i in range(count))+
                    'pub domain I=0..18446744073709551615; '
                    'helper(view input:Words)->I {return I(input.len);} '
                    'pub run(view input:Words)->I {return helper(input[0..I(input.len)]);}')
                if count == 32:
                    with self.assertRaises(Diagnostic) as caught:
                        load(source)
                    self.assertEqual(caught.exception.code, 'S_LIMIT')
                elif count == 31:
                    load(source)
                else:
                    _, saved = self.capture(source)
                    altered = saved['parsed']
                    authority = []
                    for part in altered.count_authority:
                        if part.module == 'root':
                            aliases = (('next', 'leaf0'),)
                        else:
                            i = int(part.module[4:])
                            aliases = (('next', f'leaf{i+1}'),) if i < 16 else ()
                        authority.append(replace(part, aliases=aliases))
                    altered.count_authority = tuple(authority)
                    with self.assertRaises(Diagnostic) as caught:
                        Checked('', parsed=altered, source_profile=saved['profile'])
                    self.assertEqual(caught.exception.code, 'S_VIEW')


if __name__ == '__main__':
    unittest.main()
