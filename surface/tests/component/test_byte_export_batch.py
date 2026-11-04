"""Internal export reuse must preserve per-entry contracts and failed groups."""
import importlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked,Diagnostic,Emitter
from surface.compiler.shared import emit_shared
from surface.tests.fixtures.providers import byte_interface as interface, byte_source as source, BYTE_PROVIDER as PROVIDER

batch=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.batch.emit')
ENTRIES=['header','via','window','ignore','repeated']


class ByteExportBatch(unittest.TestCase):
    def test_one_check_retains_every_fresh_emitter_source_api_and_map(self):
        with tempfile.TemporaryDirectory() as path:
            destination=Path(path)/'exports'
            for storage in ('ordinary','temporary','lazy'):
                for calls in ('inline','shared'):
                    with self.subTest(storage=storage,calls=calls),patch.object(batch,'Checked',wraps=Checked) as check:
                        products=batch.products(source(),PROVIDER,interface(),destination,ENTRIES,storage,calls)
                        self.assertEqual(check.call_count,1)
                    for item in products:
                        checked=Checked(source(),CoreLibrary(PROVIDER,interface(),destination,
                            experimental_word_outcomes=True,experimental_byte_views=True))
                        options=dict(temporary_outputs=storage!='ordinary',lazy_locals=storage=='lazy')
                        text,mapping=(Emitter(checked,**options).program_export(item['entry']) if calls=='inline'
                            else emit_shared(checked,item['entry'],**options))
                        self.assertEqual(item['core'],text)
                        self.assertEqual(item['receipt']['mappings'],mapping)
                        self.assertEqual(item['receipt']['api'],checked.api(item['entry']))
                        self.assertFalse(destination.exists())

    def test_invalid_last_entry_budget_source_and_provider_cannot_publish(self):
        with tempfile.TemporaryDirectory() as path:
            destination=Path(path)/'exports'
            for entries in ([],['header','header'],['header','missing'],['../header'],[f'entry{i}' for i in range(9)]):
                with self.subTest(entries=entries),self.assertRaises(ValueError):
                    batch.products(source(),PROVIDER,interface(),destination,entries,'ordinary','inline')
                self.assertFalse(destination.exists())
            bad=interface();bad['procedures'][0]['formals'][0]['ok']=False
            with self.assertRaises(Diagnostic):batch.products(source(),PROVIDER,bad,destination,ENTRIES,'ordinary','inline')
            with self.assertRaises(Diagnostic):batch.products(source().replace('view input','edit input'),PROVIDER,interface(),destination,ENTRIES,'ordinary','inline')
            self.assertFalse(destination.exists())

    def test_complete_manifest_existing_targets_and_io_failure_preserve_outputs(self):
        with tempfile.TemporaryDirectory() as path:
            destination=Path(path)/'exports'
            planned=batch.products(source(),PROVIDER,interface(),destination,ENTRIES,'ordinary','inline')
            original=Path.open
            def refuse_map(file,*args,**kwargs):
                if file.name.endswith('.map.json'):raise OSError('independent publication failure')
                return original(file,*args,**kwargs)
            with patch.object(Path,'open',refuse_map),self.assertRaises(OSError):batch.publish(destination,planned)
            self.assertFalse(destination.exists())
            receipt=batch.publish(destination,planned)
            self.assertEqual(json.loads((destination/'manifest.json').read_text()),receipt)
            before={p.name:p.read_bytes() for p in destination.iterdir()}
            with self.assertRaises(FileExistsError):batch.publish(destination,planned)
            self.assertEqual({p.name:p.read_bytes() for p in destination.iterdir()},before)
            empty=Path(path)/'empty';empty.mkdir()
            with self.assertRaises(FileExistsError):batch.publish(empty,planned)
            self.assertEqual(list(empty.iterdir()),[])
            link=Path(path)/'link';link.symlink_to(destination,target_is_directory=True)
            with self.assertRaises(FileExistsError):batch.publish(link,planned)
            self.assertTrue(link.is_symlink())


if __name__=='__main__':unittest.main()
