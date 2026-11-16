"""Test observations shared by the frozen owned-wrapper source packets."""
import json
from pathlib import Path
import re
import tempfile

from surface.tests.component.test_collection_instances import provider
from surface.tests.native import Diagnostic, check, export, load, request


class WrapperCase:
    def setUp(self):
        self.source = (self.packet_dir / 'source.vive').read_text()
        self.packet = json.loads((self.packet_dir / 'CASES.json').read_text())
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.path = Path(temporary.name) / 'source.vive'

    def checked(self, source=None, direct=False):
        source = self.source if source is None else source
        if direct:
            return check(source, provider())
        self.path.write_text(source)
        return load(self.path, provider(), source=source)

    def refused(self, source, code):
        for direct in (False, True):
            with self.subTest(direct=direct):
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(source, direct)
                self.assertEqual(caught.exception.code, code)

    def assert_entry(self, program):
        self.assertEqual(program.api('run')['functions'], {
            'run': {'parameters': self.packet['parameters'], 'result': self.packet['result']}})


def product(program, name='Bundle'):
    return request('owned-product', **program.fields, record=name)


def emitted(program):
    for mode in ('inline', 'shared'):
        yield export(program, 'run', calls=mode)


def carrier(core, product_name):
    """Read the actual nominal whose Ok arm owns the product and Err carries a word."""
    pattern = (r'^private variant (\w+) = Ok \w+:' + re.escape(product_name) +
               r' \| Err \w+:word$')
    name, = re.findall(pattern, core, re.MULTILINE)
    return name


def expression_types(program, function):
    fn = request('inspect', **program.fields, observations=True)['functions'][function]
    return {(site['line'], site['column']): site['type'] for site in fn['expressions']}


def at(source, snippet, word, *, start=0):
    """Locate a particular use in the independent source fixture."""
    offset = source.index(snippet, start) + snippet.index(word)
    return source.count('\n', 0, offset) + 1, offset - source.rfind('\n', 0, offset)
