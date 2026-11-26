#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the checked refusal address and compare it to authored source anchors."""
import json
from pathlib import Path
import sys
import tempfile

from check_experiments import OWNER, command

def verify(lean, scratch):
    source = OWNER / 'refusal-evidence.vive'
    provider = OWNER / 'provider.vive'
    edited = scratch / 'candidate.vive'
    alternate = scratch / 'provider.vive'
    original = source.read_text()
    original_provider = provider.read_text()
    assert 'discarded := settle(outer);' in original.splitlines()[16]
    assert 'later := settle(outer);' in original.splitlines()[18]

    def report(client=source, lib=provider, address=None):
        args = () if address is None else ('--expand', address)
        return json.loads(command(lean, '--run', '--', 'tools/OwnerRefusal.lean', client, lib, *args))

    def ordinary(client=source, lib=provider, refusal=True):
        request = {'operation': 'check', 'path': str(client), 'provider': str(lib)}
        # The request-envelope route reports semantic errors as JSON, independently
        # of the process exit convention of a direct CLI invocation.
        row = json.loads(command(lean, '--run', '--', 'SurfaceMain.lean', 'serve', stdin=json.dumps(request)+'\n'))
        return row['error']['diagnostic'] if refusal else row['result']

    def site(name, line, column):
        return dict(name=name, line=line, column=column)

    def duty(name, line, column, nominal='Box', finalizer='settle'):
        return dict(binding=site(name,line,column), nominal=nominal, finalizer=finalizer, retained=False, policy=None)

    compact = report()
    assert compact['status'] == 'explained', compact
    diagnostic = ordinary()
    assert compact['diagnostic'] == diagnostic, (compact,diagnostic)
    assert (diagnostic['code'], diagnostic['line'], diagnostic['column']) == ('S_RESOURCE', 17, 35), diagnostic
    assert diagnostic['message'] == 'consume the innermost live owner first'
    assert 'details' not in diagnostic
    chosen, held = duty('outer',11,8), duty('inner',14,12)
    expected = dict(rule='VC-004',diagnosticRule='VC-018',transition='blocked-finalizer-transfer',
                    caller='run',source=diagnostic['source'],actual=dict(line=17,column=35),call=site('settle',17,28),
                    sourceFormal='box',provider='settle_box',coreFormal='box',chosen=chosen,held=held,
                    edge=dict(kind='ordinary-provider-refusal',call=site('mint',15,17),arm=site('Err',16,13),
                              provider='mint_box',errorFormals=[],errorSingleton='0'))
    assert compact['evidence'] == expected, compact
    receipt = compact['receipt']
    assert len(receipt) == 64
    expanded = report(address=receipt)
    assert expanded['status'] == 'expanded' and expanded['receipt'] == receipt, expanded
    assert expanded['evidence'] == dict(kind='owner-refusal-evidence/1',summary=expected,
                                        liveDuties=[held,chosen],syntheticCleanup=False), expanded
    assert len(json.dumps(compact, separators=(',',':'))) < len(json.dumps(expanded, separators=(',',':')))
    assert report(address='0'*64) == {'status':'stale'}

    fixed = original.replace('              discarded := settle(outer);\n', '', 1)
    edited.write_text(fixed)
    assert ordinary(edited, refusal=False)['status'] == 'checked'
    assert report(edited) == {'status':'checked'}
    assert report(edited, address=receipt) == {'status':'stale'}
    edited.write_text(fixed.replace('              close_last :=', '              wrong := settle(outer);\n              close_last :=',1))
    other = ordinary(edited)
    assert (other['code'],other['message'],other['line'],other['column']) == (
        'S_RESOURCE','consume the innermost live owner first',22,31), other
    assert report(edited) == {'status':'unsupported','diagnostic':other}
    edited.write_text(original)
    source_control = report(edited)
    edited.write_text(original+'\n')
    new = report(edited)
    assert new['status'] == 'explained' and new['receipt'] != source_control['receipt'], new
    assert report(edited, address=source_control['receipt']) == {'status':'stale'}

    # Keep paths identical while changing the provider's private decision; the
    # closed interface shape and resulting diagnostic stay fixed.
    alternate.write_text(original_provider)
    control = report(source,alternate)
    alternate.write_text(original_provider.replace('eq seed 255', 'eq seed 254'))
    updated = report(source,alternate)
    assert (updated['status'],updated['evidence']) == ('explained', control['evidence']), updated
    assert report(source,alternate,address=control['receipt']) == {'status':'stale'}
    assert source.read_text() == original and provider.read_text() == original_provider
    print('Surface: exact first conflict, 2 ordered duties, ordinary Err(0), success-arm non-match, stale Source/provider expansion')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run without optimized Python assertions')
    if len(sys.argv) != 2:
        raise SystemExit('usage: check_refusal_evidence.py LEAN')
    with tempfile.TemporaryDirectory(prefix='vive-refusal-evidence-') as name:
        verify(Path(sys.argv[1]).resolve(), Path(name))
