"""Independent Core declaration fixtures for Surface component tests."""
from pathlib import Path

TESTS = Path(__file__).resolve().parents[1]
OWNED = TESTS / "resources/owned"
OWNER_PREFIX = (OWNED / "program.vive").read_text().split("sum Report")[0]
BYTE_HERE = TESTS / "libraries/borrowed-bytes/av1"
BYTE_PROVIDER = TESTS.parents[1] / "ports/ffmpeg/av1_obu/header.vive"


def owner_interface():
    def formal(name, ty, occupancy):
        return dict(name=name, ty=ty, loanFrom=None, **dict(zip(('entry', 'ok', 'err'), occupancy)))
    ty = {'kind': 'nominal', 'name': 'ExitResource', 'arguments': []}
    procedures = []
    for name, occupancy in [('open_owner', (False, True, False)), ('read_owner', (True, True, True)),
                            ('close_owner', (True, False, False))]:
        procedures.append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=[
            formal('owner', ty, occupancy), formal('data', {'kind': 'word'}, (False, True, True))]))
    return dict(procedures=procedures, nominals=[dict(name='ExitResource', params=[], resource=True,
                                                   hostOwned=False, constructible=False)])


def byte_interface():
    def formal(name, ty, entry, ok, err):
        return dict(name=name, ty={'kind': ty}, entry=entry, ok=ok, err=err, loanFrom=None)
    return dict(nominals=[], procedures=[dict(name='av1_sized_obu_header', params=[], keyParams=[], orderParams=[],
        formals=[formal('input', 'bytes', True, True, True),
                 *(formal(n, 'word', False, True, False) for n in ('span', 'payload', 'kind'))])])


def byte_source():
    return (BYTE_HERE / 'program.vive').read_text()
