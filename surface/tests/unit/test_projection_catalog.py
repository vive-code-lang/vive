"""Project a physical host worker into an importing logical call."""
from pathlib import Path
import tempfile
import unittest

from surface.tools.native_frontend import Diagnostic, request


PROVIDER = """pub host Container size:word
pub proc read_size in answer?:word val source:Container ok = answer err =
  field answer source Container.size
  return ok
end
"""
CLIENT = """import "provider.vive" (Container, read_size)
pub fn observe(input:Container):word => read_size(input)?
"""


class ProjectionCatalog(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.client = root/'client.vive'
        self.client.write_text(CLIENT)
        self.provider = root/'provider.vive'

    def test_parameter_and_result_positions_follow_the_current_provider(self):
        self.provider.write_text(PROVIDER)

        def read():
            row, = request('signature', path=str(self.client), entry='read_size')['signatures']
            core = request('emit-core-export', path=str(self.client), entry='observe',
                           outputDir=str(self.client.parent))['core']
            request('check', path=str(self.client), source=core)
            return row

        first = read()
        changed = PROVIDER.replace('answer?:word val source:Container', 'val source:Container answer?:word')
        self.provider.write_text(changed.replace('source', 'current'))
        second = read()
        for row, name in ((first, 'source'), (second, 'current')):
            self.assertEqual(row['parameters'], [{'name': name, 'mode': 'val', 'type': 'Container'}])
            self.assertEqual(row['success'], [{'name': 'answer', 'type': 'word'}])
            self.assertEqual(row['frame']['err'], [name + ':Container'])

    def test_changed_provider_is_checked_before_reuse(self):
        for original, replacement, message, file, line in (
            ('pub proc', 'proc', 'does not export', self.client, 1),
            ('size:word', 'size:Missing[]', "unknown record 'Missing'", self.provider, 1),
            ('val source', 'val answer', 'duplicate argument', self.provider, 2),
            ('val source:Container ok = answer', 'source:Container ok answer:word',
             'must remain live on both exits', self.provider, 2),
            ('source:Container', 'source:word', 'expected word', self.client, 2),
            ('ok = answer', 'ok =', 'returns 0 results', self.client, 2),
            ('val source', 'index:word val source', 'expects 2 inputs', self.client, 2),
        ):
            with self.subTest(replacement=replacement):
                self.provider.write_text(PROVIDER.replace(original, replacement))
                with self.assertRaisesRegex(Diagnostic, message) as error:
                    request('check', path=str(self.client))
                site = error.exception.token
                self.assertEqual((Path(site.source), site.line), (file, line))
        self.provider.write_text(PROVIDER)
        request('check', path=str(self.client))
