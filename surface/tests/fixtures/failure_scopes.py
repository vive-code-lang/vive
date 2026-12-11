"""Independent held-choice declarations and isolated failure-scope requests."""
from pathlib import Path

from surface.tests.fixtures.frames import formal, nominal, procedure
from surface.tests.native import Provider, export, load

HERE = Path(__file__).resolve().parents[1] / 'resources/failure-scope'
PROVIDER = HERE.parent / 'stored-choice/lossless/provider.vive'


def interface():
    word = {'kind': 'word'}
    owner = nominal('HeldChoice')
    return dict(nominals=[dict(name='HeldChoice', params=[], resource=True,
                               hostOwned=False, constructible=False, fields=[], anchor=None)], procedures=[
        procedure('make_choice', [
            *(formal(n, word, (True, True, True)) for n in ('arm', 'tag', 'cleanup')),
            formal('owner', owner, (False, True, False)), formal('code', word, (False, False, True))]),
        procedure('take_choice', [
            formal('owner', owner, (True, False, False)), formal('value', word, (False, True, False)),
            formal('code', word, (False, False, True))]),
        procedure('close_choice', [
            formal('owner', owner, (True, False, False)), formal('done', word, (False, True, False)),
            formal('code', word, (False, False, True))]),
        procedure('fail_work', [
            formal('code', word, (True, True, True)), formal('result', word, (False, True, True))]),
    ])


def library(data=None):
    return Provider(PROVIDER, interface() if data is None else data)


def probe(source, provider, *, source_name='<source>', **features):
    return load(source_name, provider, source=source, source_profile='control',
                experimental_failure_scopes=True, isolated_failure_scopes=True, **features)


def exports(program, entry):
    return tuple(export(program, entry, calls=mode) for mode in ('inline', 'shared'))
