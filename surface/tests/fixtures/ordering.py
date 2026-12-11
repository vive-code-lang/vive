"""Synthetic ordering provider for source and receipt tests."""
from copy import deepcopy
from importlib import import_module
import json

from surface.tests.native import Provider

ordering = import_module('surface.tests.host-ordering.algorithm.evidence')


def _procedure(name, inputs, outputs, *, value_words):
    formals = [
        dict(name=n, ty={'kind': 'word'} if ty == 'word' else {'kind': 'host-record', 'name': ty},
             entry=True, ok=True, err=True, valueInput=value_words or ty != 'word', loanFrom=None)
        for n, ty in inputs
    ]
    formals.extend(dict(name=n, ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None)
                   for n in outputs)
    return dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals)


def result_procedure(name, inputs):
    return _procedure(name, inputs, ('tag', 'payload'), value_words=False)


def provider_interface(host_schema, export=None):
    nominals = [
        dict(name=row['name'], params=[], resource=False, hostOwned=False, anchor=None,
             constructible=True, hostView=True,
             fields=[dict(name=f['name'], ty=deepcopy(f['type'])) for f in row['fields']])
        for row in host_schema
    ]
    procedures = [dict(name='ordering_host')]
    for name, inputs in ordering.SIGNATURES.items():
        procedures.append(_procedure(name, inputs, ('result',), value_words=True))
    if export is not None:
        procedures.append(result_procedure('surface_export', export))
    return dict(nominals=nominals, procedures=procedures)


def host_library():
    plan = json.loads((ordering.ROOT / ordering.OLD_PLAN).read_text())
    return Provider.for_source(ordering.ROOT / ordering.PROVIDER, provider_interface(plan['host_schema']))
