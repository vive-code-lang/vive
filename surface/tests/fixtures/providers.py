"""Independent Core declaration fixtures for Surface component tests."""
from pathlib import Path

from surface.tests.fixtures.frames import formal, nominal, procedure

TESTS = Path(__file__).resolve().parents[1]
OWNED = TESTS / "resources/owned"
OWNER_PREFIX = (OWNED / "program.vive").read_text().split("sum Report")[0]
BYTE_HERE = TESTS / "libraries/borrowed-bytes/av1"
BYTE_PROVIDER = BYTE_HERE / "header.vive"


def owner_interface():
    ty = nominal('ExitResource')
    procedures = []
    for name, occupancy in [('open_owner', (False, True, False)), ('read_owner', (True, True, True)),
                            ('close_owner', (True, False, False))]:
        procedures.append(procedure(name, [
            formal('owner', ty, occupancy), formal('data', {'kind': 'word'}, (False, True, True))]))
    return dict(procedures=procedures, nominals=[dict(name='ExitResource', params=[], resource=True,
                                                   hostOwned=False, constructible=False)])


def byte_interface():
    return dict(nominals=[], procedures=[procedure('av1_sized_obu_header', [
        formal('input', {'kind': 'bytes'}, (True, True, True)),
        *(formal(n, {'kind': 'word'}, (False, True, False)) for n in ('span', 'payload', 'kind')),
    ])])


def byte_source():
    return (BYTE_HERE / 'program.vive').read_text()
