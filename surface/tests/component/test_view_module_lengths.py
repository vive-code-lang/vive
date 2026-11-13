"""Linked view members remain local fields rather than imported values."""
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import Graph, load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared


class ViewModuleLengths(unittest.TestCase):
    def tree(self, root, family='Bytes', mode='view', expression='input.len', declarations=''):
        root.joinpath('library.vive').write_text('module library; pub domain N=0..255; '
            + declarations + f' pub size({mode} input:{family})->N {{return N({expression});}}')
        source=root/'client.vive'
        source.write_text('module client; import library as lib; '
            f'pub size({mode} input:{family})->lib.N {{return lib.size(input);}}')
        return source

    def test_exact_normal_view_lengths_link_in_both_routes(self):
        for family,mode,operation in [('Bytes','view','bytes.len'),('Bytes','edit','bytes.len'),
                                      ('Words','view','span.len')]:
            with self.subTest(family=family,mode=mode), tempfile.TemporaryDirectory() as directory:
                checked=load(self.tree(Path(directory),family,mode))
                for shared in (False,True):
                    text,mapping=emit_shared(checked,'size') if shared else Emitter(checked).program_export('size')
                    self.assertIn(operation+' ',text)
                    self.assertTrue(mapping)

    def test_other_members_do_not_receive_length_authority(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(Diagnostic):
            load(self.tree(Path(directory),expression='input.capacity'))

    def test_unknown_local_roots_do_not_receive_length_authority(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(Diagnostic):
            load(self.tree(Path(directory),expression='missing.len'))

    def test_nominal_lookalikes_do_not_receive_length_authority(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(Diagnostic):
            root=Path(directory)
            root.joinpath('library.vive').write_text('module library; pub domain N=0..255; '
                'pub domain Bytes=0..255; pub size(input:Bytes)->N {return N(input.len);}')
            source=root/'client.vive';source.write_text('module client; import library as lib; '
                'pub size(input:lib.Bytes)->lib.N {return lib.size(input);}')
            load(source)

    def test_import_qualified_values_remain_refused(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(Diagnostic):
            source=self.tree(Path(directory))
            source.write_text(source.read_text().replace('lib.size(input)','lib.len'))
            load(source)

    def test_raw_profile_does_not_gain_view_authority(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(Diagnostic):
            graph=Graph(self.tree(Path(directory)),source_profile=SourceProfile.CONTROL)
            graph.check(graph.read(graph.entry,None))


if __name__=='__main__':
    unittest.main()
