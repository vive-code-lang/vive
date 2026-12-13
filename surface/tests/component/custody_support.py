"""Independent authored custody fixture and explicit synthetic Reader metadata."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/context/custody'
PROVIDER = ROOT/'surface/tests/resources/count-iteration/preserved/provider.vive'
ORACLE = json.loads((PACKET/'oracle.json').read_text())
CLIENT = PACKET / 'reader.vive'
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
