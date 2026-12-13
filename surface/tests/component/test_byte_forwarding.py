"""A public import forwards whole calls and a named constant selects a prefix."""
import json
import subprocess

from surface.tests.fixtures.byte_crc import CASES, FORWARDING, TESTS, ByteCRC
from surface.tests.native import Diagnostic, load

PACKET = json.loads((FORWARDING / 'CASES.json').read_text())


class ByteForwarding(ByteCRC):
    def test_forwarded_and_explicit_origins_reach_the_same_windows(self):
        self.replay(self.forward, CASES['lawful_window_cases'] + PACKET['prefix_rows'])
        self.replay(self.explicit, PACKET['prefix_rows'])

    def test_bound_argument_leaves_only_the_unbound_parameters(self):
        declarations = TESTS.parents[1] / 'core/.lake/build/bin/declarations'
        for source in (self.explicit, self.forward):
            graph = json.loads(subprocess.check_output([declarations, source]))
            entries = {p['name']: p['formals'] for p in graph['procedures']}
            self.assertEqual(entries.keys(), PACKET['api_literals'].keys())
            reply = entries['whole'][-1]['ty']
            for name, api in PACKET['api_literals'].items():
                with self.subTest(source=source.name, entry=name):
                    view, *counts, out = entries[name]
                    self.assertEqual(view['ty']['kind'], 'bytes')
                    self.assertEqual(out['ty'], reply)
                    expected = api['functions'][name]['parameters'][1:]
                    for role, (label, ty) in zip(counts, expected, strict=True):
                        self.assertEqual((role['name'], role['ty']['bounds']), (label, api['domains'][ty]))

    def test_invalid_bound_arguments_cannot_change_the_view_or_nominal_count(self):
        source = self.forward.read_text()
        targets = [
            'crc.checksum(input)', 'crc.missing(input)', 'crc.read_size(input)',
            'crc.whole(input: 0)', 'crc.window(.., first: 0, absent: 0)',
            'crc.window(.., first: 0, first: 1)', 'crc.window(.., first: false)',
            'crc.window(.., first: 4294967296)', 'crc.window(.., first: prefix)',
        ]
        for target in targets:
            body = f'\npub fn bad(input:bytes, last:crc.Count):crc.Reply => {target}?\n'
            with self.subTest(target=target), self.assertRaises(Diagnostic):
                load(self.forward, source=source + body)
        body = ("\ndomain Count = 0..=u32.max\n"
                "pub fn bad(input:bytes, last:Count):crc.Reply => prefix(..)?\n")
        with self.assertRaises(Diagnostic):
            load(self.forward, source=source + body)

    def test_forwarder_rechecks_changed_target_access(self):
        load(self.forward)
        source = self.crc.read_text()
        self.crc.write_text(source.replace('pub fn window(input:bytes', 'pub fn window(edit input:mutbytes'))
        with self.assertRaises(Diagnostic):
            load(self.forward)
        self.crc.write_text(source)
        self.replay(self.forward, PACKET['prefix_rows'][:1])
