"""Count/Words admission and reconstructed authority, separate from runtime."""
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
from surface.compiler import count_iteration as counts
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component.test_count_bytes import parsed_group

HERE = Path(__file__).resolve().parents[1] / 'count-iteration/words'
STANDALONE = '''module words;
pub domain N=0..18446744073709551615;
pub total(view input:Words,end:N)->N {
  result:N:=0;for i in 0..end {result=result+N(input[i]);}return result;
}'''


class CountWords(unittest.TestCase):
    @contextmanager
    def project(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for path in HERE.glob('*.vive'):
                shutil.copy2(path, root / path.name)
            yield root, root / 'source.vive'

    def test_standalone_and_complete_source_graph_emit_both_routes(self):
        checked = Checked(STANDALONE, source_profile=SourceProfile.READONLY_BYTES)
        Emitter(checked).program_export('total')
        emit_shared(checked, 'total')
        with self.project() as (_, source):
            checked = load(source)
            self.assertFalse(checked.externals)
            self.assertEqual(len(checked.api()['functions']), 7)
            for entry in checked.api()['functions']:
                Emitter(checked).program_export(entry)
                emit_shared(checked, entry)

    def test_unused_mixed_carriers_records_and_prototypes_remain_excluded(self):
        additions = [
            'unused(view input:Bytes)->Bool{return true;}',
            'record Box { value:N; }',
            'unused(view input:Words)->Words{return input;}',
            'sum Box { Saved(Words) }',
            'unused(view input:Words)->Bool{saved:Words:=input;return true;}',
            'unused(view input:Words)->Bool;',
            'unused(edit input:Words)->Bool{return true;}',
            'unused(view a:Words,view b:Words)->Bool{return true;}',
        ]
        for addition in additions:
            with self.subTest(addition=addition), self.assertRaises(Diagnostic):
                Checked(STANDALONE + addition, source_profile=SourceProfile.READONLY_BYTES)
        with self.project() as (root, source):
            leaf = root / 'types.vive'
            leaf.write_text(leaf.read_text()+'record Box { value:Count; }')
            with self.assertRaises(Diagnostic):
                load(source)

    def test_unused_count_and_word_functions_share_the_gate(self):
        text = '''module separate;pub domain N=0..7;
        unused(view input:Words)->Bool{return true;}
        pub run(end:N)->N{last:N:=0;for i in 0..end {last=i;}return last;}'''
        Checked(text, source_profile=SourceProfile.READONLY_BYTES)
        with self.assertRaises(Diagnostic):
            Checked(text + 'unused_raw()->N;', source_profile=SourceProfile.READONLY_BYTES)

    def test_standalone_requires_current_metadata(self):
        group = parsed_group(STANDALONE)
        self.assertIs(counts.preflight([group], SourceProfile.READONLY_BYTES), False)
        variants = [replace(group, **{field: None}) for field in
                    ('public', 'imports', 'projections', 'aliases')]
        variants += [replace(group, imports=frozenset({'absent'})),
                     replace(group, aliases=(('absent', 'absent'),)),
                     replace(group, projections=('unchecked',))]
        for group in variants:
            with self.subTest(group=group), self.assertRaises(Diagnostic):
                counts.preflight([group], SourceProfile.READONLY_BYTES)

    def test_actual_linked_authority_replays_and_refuses_poisoning(self):
        saved = {}
        def receive(*args, **kwargs):
            saved['parsed'] = deepcopy(kwargs['parsed'])
            saved['profile'] = kwargs.get('source_profile')
            return Checked(*args, **kwargs)
        with self.project() as (_, source), patch('surface.compiler.modules.Checked', side_effect=receive):
            checked = load(source)
        parsed = saved['parsed']
        replay = Checked('', parsed=deepcopy(parsed), source_profile=saved['profile'])
        self.assertEqual(replay.api('total'), checked.api('total'))
        parts = parsed.count_authority
        variants = [None, parts[:-1], (*parts, parts[0]),
            tuple(replace(p, public=p.public | frozenset({'ghost'})) if p.module == 'worker' else p for p in parts),
            tuple(replace(p, aliases=(('bad', 'absent'),)) if p.module == 'word_counts' else p for p in parts),
            tuple(replace(p, aliases=(('back', 'word_counts'),)) if p.module == 'types' else p for p in parts)]
        for authority in variants:
            altered = deepcopy(parsed)
            altered.count_authority = authority
            altered.dag_approved = True
            with self.subTest(authority=authority), self.assertRaises(Diagnostic):
                Checked('', parsed=altered, source_profile=saved['profile'])
        altered = deepcopy(parsed)
        del altered.count_authority
        with self.assertRaises(Diagnostic):
            Checked('', parsed=altered, source_profile=saved['profile'])

    def test_explicit_adoption_of_former_unused_count_refusal(self):
        from surface.tests.component.test_word_module_dag import WordModuleDAG
        with WordModuleDAG().project() as (root, source):
            path = root / 'types.vive'
            path.write_text(path.read_text()+
                'unused()->Word {for i in 0..Word(1) {} return Word(0);}')
            load(source)

    def test_index_and_zero_body_obligations_are_preserved(self):
        for old, new in [('result=result+N(input[i]);', 'i=i+1;'),
                         ('0..end', '0..0'),
                         ('return result;', 'return i;')]:
            text = STANDALONE.replace(old, new)
            if old == '0..end':
                text = text.replace('result=result+N(input[i]);', 'result=missing;')
            with self.subTest(text=text), self.assertRaises(Diagnostic):
                Checked(text, source_profile=SourceProfile.READONLY_BYTES)


if __name__ == '__main__':
    unittest.main()
