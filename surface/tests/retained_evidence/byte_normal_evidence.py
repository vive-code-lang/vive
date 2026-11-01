"""Shared provenance and API checks for the normal byte evidence campaigns."""
import hashlib
import json
import re

FREEZES = {
    'normal-tools.json': '9405f57011fb3ac6a02233e2d92edb83a6f86548',
    'candidate.json': 'a735e6604ecc5410a05663705625d20c88a84948',
    **dict.fromkeys(['candidate-corrections.json', 'resource-identity.json', 'resource-identity.vive',
                    'resource-identity-provider.vive'], 'fb0f83b30f7b4958b6d93f0921a8951351ab48af'),
    'candidate-runtime.json': '20d8c7846e983d3256923170f4477fd5f2c230eb',
    **dict.fromkeys(['host/cases.json', 'host/source.vive', 'host/provider.vive', 'host/leaf.vive', 'host/provider.c'],
                   '79d8c78d8795551cc1ea2bdced19d8635782feb0')}


def base(data, route):
    assert data['status'] == 'passed' and data['route'] == route
    assert data['source_dirty'] is False and data['normal_byte_admission'] is True
    assert data['freezes'] == FREEZES
    for key in ('source_revision', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', data[key])


def api_identity(api):
    contract = {k: v for k, v in api.items() if k != 'fingerprint'}
    assert hashlib.sha256(json.dumps(contract, sort_keys=True, separators=(',', ':')).encode()).hexdigest() == api['fingerprint']


def native_reply(actual, expected):
    assert type(actual['ok']) is bool
    assert all(type(w) is int and 0 <= w < 2**64 for w in actual['words'])
    if 'host_calls' in actual:
        assert type(actual['host_calls']) is int and actual['host_calls'] >= 0
    assert actual == expected
