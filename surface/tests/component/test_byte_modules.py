"""A client of the CRC library borrows checked windows and retains nominal domains."""
from surface.tests.fixtures.byte_crc import ALGORITHM, CASES, ByteCRC
from surface.tests.native import Diagnostic, load


class ByteModules(ByteCRC):
    def test_windows_and_provider_refusals(self):
        self.replay(self.explicit, CASES['lawful_window_cases'])
        for row in CASES['scripted_provider_refusals']:
            source = (ALGORITHM / row['provider']).read_text()
            self.reader.write_text(source.replace('\nproc ', '\npub proc '))
            self.replay(self.explicit, [row])
            self.replay(self.forward, [row])

    def test_private_helpers_and_same_shaped_domains_do_not_cross_imports(self):
        original = self.explicit.read_text()
        edits = [
            ('crc.whole(input)', 'crc.checksum(input)'),
            ('crc.whole(input)', 'crc.read_size(input)'),
            ('first last:crc.Count', 'first last:crc.Byte'),
            ('first last:crc.Count', 'first last:Count'),
            ('whole(input:bytes)', 'whole(input:Bytes)'),
        ]
        for before, after in edits:
            source = original.replace(before, after)
            source += '\ndomain Count = 0..=u32.max\ndomain Bytes = 0..=9\n'
            with self.subTest(change=after), self.assertRaises(Diagnostic):
                load(self.explicit, source=source)

    def test_current_sources_decide_visibility_and_availability(self):
        load(self.explicit)
        original = self.crc.read_text()
        for altered in (original.replace('pub fn whole', 'fn whole'),
                        original + '\nfn unused():word => absent()?\n'):
            self.crc.write_text(altered)
            with self.assertRaises(Diagnostic):
                load(self.explicit)
        self.crc.write_text(original)
        load(self.explicit)
        self.reader.unlink()
        with self.assertRaises(Diagnostic):
            load(self.explicit)

    def test_unrelated_domains_and_word_views_leave_byte_calls_unchanged(self):
        (self.crc.parent / 'extra.vive').write_text('pub domain Bytes = 0..=9\n')
        for path in (self.explicit, self.crc):
            path.write_text('import "extra.vive" as extra\n' + path.read_text()
                            + '\nfn scalar(n:extra.Bytes):extra.Bytes => n\n'
                            'fn unused(words:word[]):word => words.len\n')
        self.replay(self.explicit, CASES['lawful_window_cases'][:2])
