"""Exercise the independent CRC observations through typed modules and relocated exports."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import request

TESTS = Path(__file__).resolve().parents[1]
BORROW = TESTS / 'libraries/borrowed-bytes'
MODULES = BORROW / 'modules'
FORWARDING = BORROW / 'forwarding'
ALGORITHM = TESTS / 'algorithms/crc32'
CASES = json.loads((ALGORITHM / 'CASES.json').read_text())


class ByteCRC(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))

        def copy(path):
            target = self.root / path.relative_to(BORROW)
            target.parent.mkdir(exist_ok=True)
            return shutil.copyfile(path, target)

        self.reader = copy(BORROW / 'helpers/typed.vive')
        self.crc = copy(MODULES / 'checksum.vive')
        self.explicit = copy(MODULES / 'client.vive')
        self.forward = copy(FORWARDING / 'typed.vive')

    def replay(self, source, rows):
        out = self.root / 'export'
        out.mkdir(exist_ok=True)
        entries = list(dict.fromkeys(row['entry'] for row in rows))
        products = request('export-group', path=source, outputDir=out, entries=entries, bundle=True)
        clients = {}
        for product in products['entries']:
            name = product['entry']
            bundle = out / (name + '.vive')
            bundle.write_text(product['core'])
            clients[name] = [(source, name), (bundle, product['core_entry'])]
        for row in rows:
            expected = row['expected']
            if expected['status'] == 'trap':
                # The independent direct Core control returns err on invalid geometry.
                observation = dict(status='err', result=None)
            else:
                value = expected['value']
                result = dict(tag=expected['reply'], payload=[] if value is None else [value])
                observation = dict(status='ok', result=result)
            for path, entry in clients[row['entry']]:
                with self.subTest(case=row['id'], source=path.name, entry=entry):
                    inputs = ['hex:' + row['hex'], *row['inputs']]
                    got = request('run', path=path, entry=entry, inputs=inputs)
                    self.assertEqual(got['observation'], observation)
