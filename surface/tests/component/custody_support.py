"""Independent authored custody fixture and explicit synthetic Reader metadata."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Provider, load, request

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/context/custody'
PROVIDER = ROOT/'surface/tests/resources/count-iteration/preserved/provider.vive'
ORACLE = json.loads((PACKET/'oracle.json').read_text())
SOURCE = '\n'.join(ORACLE['fixtures']['client.vive']) + '\n'


def reader_interface(retained=False):
    # Literal declaration roles from the independent Reader contract, not a
    # synthesized successful Core snapshot or observation of this Source client.
    word = dict(kind='word')
    owner = dict(kind='nominal', name='Reader', arguments=[])
    def formal(name, kind, entry, ok, err):
        return dict(name=name, ty=kind, entry=entry, ok=ok, err=err, loanFrom=None)
    def procedure(name, mask):
        return dict(name=name, params=[], keyParams=[], orderParams=[], formals=[
            formal('h', owner, *mask), formal('code', word, False, True, True)])
    result = dict(nominals=[dict(name='Reader', params=[], resource=True,
        hostOwned=False, constructible=False, anchor=None, fields=[])], procedures=[
        procedure('open_reader', (False, True, False)),
        procedure('read_reader', (True, True, True)),
        procedure('close_reader', (True, False, False))])
    if retained:
        result['procedures'].append(procedure('refuse_close_reader', (True, False, True)))
    return result


class SourceFixture(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='vive-custody-source-')
        self.addCleanup(temporary.cleanup)
        self.path = Path(temporary.name).resolve()/'client.vive'
    def provider(self, retained=False):
        path = ROOT/'surface/tests/resources/count-iteration/scopes/providers/retained.vive' if retained else PROVIDER
        return Provider.for_source(path, deepcopy(reader_interface(retained)))

    def checked(self, source=SOURCE, retained=False):
        self.path.write_text(source)
        return load(self.path, self.provider(retained))

    def sites(self, source=SOURCE, retained=False):
        self.path.write_text(source)
        provider = self.provider(retained)
        return request('authoring-sites', path=str(self.path), source=source,
                       provider=str(provider.entry), providerInterface=provider.interface,
                       providerOptions=provider.options, profile='readonly-bytes',
                       sourceName=str(self.path))

    def select(self, report, name):
        expected = ORACLE['selections'][name]
        found = [site for site in report['statements']
                 if site['function'] == self.function_ref(expected['function'])
                 and site['ordinal'] == expected['statement']
                 and site['head_span'] == expected['head_span']]
        self.assertEqual(len(found), 1, name)
        return found[0]

    def function_ref(self, name):
        row = ORACLE['functions'][name]
        return dict(file=str(self.path), ordinal=row['ordinal'], name_span=row['name_span'], name=name)

    def assert_binding(self, actual, label):
        row = ORACLE['bindings'][label]
        self.assertEqual(actual['function'], self.function_ref(row['function']))
        self.assertEqual(actual['ordinal'], row['ordinal'])
        self.assertEqual(actual['name_span'], row['span'])
        self.assertEqual(actual['name'], row['name'])
        self.assertEqual(actual['type'], row['type'])
        self.assertEqual(actual['mode'], 'edit' if row.get('role') == 'edit-input' else None)

