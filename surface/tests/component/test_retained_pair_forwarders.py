"""A module can re-export both edit grants without revealing their storage."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.component.test_retained_collection_pair import BATCH, CLIENT, fixture, refused, replay
from surface.tests.fixtures.core import BIN, provider_interface

ALIAS = 'module bridge\npub import batch (join)\n'
WRAPPER = """module bridge
import batch
pub fn join(edit vec donor:batch.Numbers)
  batch.join(edit vec, edit donor)?
"""
# The independent element-by-element control covers donors of size 0..2.
MANUAL = """  count := donor.storage.len
  guard count <= 2
  v.reserve(edit vec.storage, count)?
  if count != 0
    last := v.pop(edit donor.storage)?
    if count == 2
      first := v.pop(edit donor.storage)?
      v.push(edit vec.storage, move first)?
    v.push(edit vec.storage, move last)?
"""


def forward(directory, bridge, batch=BATCH, client=CLIENT):
    (Path(directory) / 'bridge.vive').write_text(bridge)
    return fixture(directory, batch, client.replace(', join)', ')\nimport bridge (join)'))


class RetainedPairForwarders(unittest.TestCase):
    def test_reexport_and_wrapper_match_reserve_and_move(self):
        manual = BATCH.replace('  append(edit vec.storage, edit donor.storage)?', MANUAL)
        with tempfile.TemporaryDirectory() as directory:
            for name, batch, bridge in [('manual', manual, ALIAS), ('alias', BATCH, ALIAS),
                                        ('wrapper', BATCH, WRAPPER)]:
                with self.subTest(form=name):
                    replay(self, forward(directory, bridge, batch))

    def test_grants_visibility_and_effects_cross_the_bridge(self):
        cycle = BATCH[:BATCH.index('pub fn join')].replace('module batch', 'module batch\npub import bridge (join)')
        probes = (
            (BATCH, WRAPPER.replace('edit donor)', 'edit vec)'), 'duplicate slot'),
            (BATCH, WRAPPER.replace('Numbers)', 'Numbers) !{spawn}'), "requires !{spawn}"),
            (BATCH, ALIAS.replace('(join)', '(append as join)'), "does not export 'join'"),
            (cycle, ALIAS, "cyclic re-export of 'join'"),
        )
        with tempfile.TemporaryDirectory() as directory:
            alias = CLIENT.replace('invoke join vec donor', 'invoke join vec vec')
            refused(self, forward(directory, ALIAS, client=alias), 'duplicate slot')
            for batch, bridge, reason in probes:
                with self.subTest(reason=reason):
                    refused(self, forward(directory, bridge, batch), reason)

    def test_public_wrapper_is_a_module_entry(self):
        with tempfile.TemporaryDirectory() as directory:
            path = forward(directory, WRAPPER).with_name('bridge.vive')
            grants = next(p['formals'] for p in provider_interface(path)['procedures'] if p['name'] == 'join')
            self.assertEqual(len(grants), 2)
            for grant in grants:
                self.assertTrue(grant['entry'] and grant['ok'] and grant['err'])
            host = subprocess.run([BIN / 'nativeC', 'export', path, 'join', 'vive_join'],
                                  capture_output=True, text=True)
            self.assertNotEqual(host.returncode, 0)
            self.assertIn("cannot expose 'batch.Numbers'", host.stderr)
