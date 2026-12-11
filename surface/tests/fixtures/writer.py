"""Independent declarations for the buffered writer and its uncertain state."""
from pathlib import Path

UNCERTAINTY = Path(__file__).resolve().parents[1] / 'resources/buffered-writer/uncertainty'
WORD = {'kind': 'word'}


def nominal(name):
    return dict(kind='nominal', name=name, arguments=[])


def formal(name, ty, bits):
    return dict(name=name, ty=ty, loanFrom=None,
                **dict(zip(('entry', 'ok', 'err'), bits)))


def writer_interface():
    declarations = [dict(name=n, params=[], resource=True, hostOwned=False,
                         constructible=False, anchor=None, fields=[])
                    for n in ('Clean', 'Dirty', 'Uncertain')]
    declarations.append(dict(name='WriteState', params=[], hostOwned=False, constructible=False, alternatives=[
        dict(name='Cleaned', payload=[nominal('Clean')]),
        dict(name='DirtyLeft', payload=[nominal('Dirty'), WORD]),
        dict(name='NoReceipt', payload=[nominal('Uncertain'), WORD])]))
    procs = []
    def add(name, fields):
        procs.append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=fields))
    add('open_writer', [formal('owner', nominal('Clean'), (False, True, False)),
                        formal('data', WORD, (False, True, True))])
    for name, before, after in (('queue', 'Clean', 'Dirty'),
                                ('retry_known', 'Dirty', 'Clean'),
                                ('resolve', 'Uncertain', 'Clean')):
        words = [formal(n, WORD, (True, True, True)) for n in ('a', 'b')] if name == 'queue' else []
        add(name, [formal('owner', nominal(before), (True, False, True)), *words,
                   formal('next', nominal(after), (False, True, False)),
                   formal('data', WORD, (False, False, True))])
    add('flush_outcome', [formal('owner', nominal('Dirty'), (True, False, False)),
                          formal('out', nominal('WriteState'), (False, True, False))])
    for name, kind in (('close_clean', 'Clean'), ('discard_dirty', 'Dirty'),
                       ('release_unknown', 'Uncertain')):
        add(name, [formal('owner', nominal(kind), (True, False, False)),
                   formal('data', WORD, (False, True, True))])
    return dict(procedures=procs, nominals=declarations)
