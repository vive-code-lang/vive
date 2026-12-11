"""Synthetic ordering provider for source and receipt tests."""
from copy import deepcopy
from importlib import import_module
import json

from surface.tests.native import Provider

ordering = import_module('surface.tests.host-ordering.algorithm.evidence')


def provider_interface(host_schema):
    nominals = [
        dict(name=row['name'], params=[], resource=False, hostOwned=False, anchor=None,
             constructible=True, hostView=True,
             fields=[dict(name=f['name'], ty=deepcopy(f['type'])) for f in row['fields']])
        for row in host_schema
    ]
    procedures = [dict(name='ordering_host')]
    for name, inputs in ordering.SIGNATURES.items():
        formals = [
            dict(name=n, ty={'kind': 'word'} if ty == 'word' else {'kind': 'host-record', 'name': ty},
                 entry=True, ok=True, err=True, valueInput=True, loanFrom=None)
            for n, ty in inputs
        ]
        formals.append(dict(name='result', ty={'kind': 'word'}, entry=False, ok=True, err=False, loanFrom=None))
        procedures.append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=formals))
    return dict(nominals=nominals, procedures=procedures)


def host_library():
    plan = json.loads((ordering.ROOT / ordering.OLD_PLAN).read_text())
    return Provider.for_source(ordering.ROOT / ordering.PROVIDER, provider_interface(plan['host_schema']))
