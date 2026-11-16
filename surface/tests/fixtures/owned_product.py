"""Projection inputs for the private owned-product worker qualification."""
from pathlib import Path

from surface.tests.native import Provider, check, request

PROVIDER = Path(__file__).resolve().parents[3] / 'core/std/owned_vector.vive'
SOURCE = '''module owned;
domain Meta=0..17; domain Other=0..17; domain Done=0..0;
resource Numbers using discard;
discard(take owner:Numbers)->Result[Done,Done] = vector_drop[word];
pub run(n:Meta)->Meta{return n;}
'''

FIELDS = [('data', 'Numbers'), ('stamp', 'Meta'), ('ready', 'Bool')]


def interface():
    formal = dict(name='vec', ty={'kind': 'buffer', 'element': {'kind': 'parameter', 'name': 'T'}},
                  entry=True, ok=False, err=False, loanFrom=None)
    return dict(nominals=[], procedures=[dict(name='vector_drop', params=['T'],
                keyParams=[], orderParams=[], formals=[formal])])


def checked(source=SOURCE, data=None):
    return check(source, Provider.for_source(PROVIDER, interface() if data is None else data))


def product(model, fields=FIELDS, *, record='Bundle', core_name='OwnedTrial'):
    return request('owned-product', **model.fields, record=record, coreName=core_name, fields=fields)


def declared(model, record='Bundle'):
    return request('owned-product', **model.fields, record=record)
