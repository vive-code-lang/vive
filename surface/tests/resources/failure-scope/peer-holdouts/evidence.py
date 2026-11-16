"""Validate local execution of the independently authored Core holdout packet."""
from collections import defaultdict
from copy import deepcopy
import json
from pathlib import Path, PurePosixPath
import re
from ..evidence import custody_checked

HERE = Path(__file__).resolve().parent
SCOPE = ('Six independent peer-authored histories replayed locally with GCC/Clang O2 and '
         'scripted Core Reference; no sanitizer, native-fault recovery, general provider '
         'equivalence or public syntax admission is implied by this additional packet.')


def expected():
    packet = json.loads((HERE/'holdouts.json').read_text())
    rows = {}
    for case in packet['cases']:
        for policy in ('keep','replace'):
            for strategy in ('inline','shared','manual'):
                for receiver in ('gcc','clang-18','reference'):
                    text = case['expected_reference_stdout' if receiver=='reference' else 'expected_native_stdout']
                    rows[receiver,policy,strategy,case['id']] = text
    assert len(rows)==108
    return packet,rows


def archive(directory, root, revision):
    commands = json.loads((directory/'commands.json').read_text())
    def norm(text):
        return text.replace(str(directory),'$RUNS').replace(
            str(root/'.local/spec-tools/lean-4.19.0-linux/bin/lean'),'$LEAN').replace(str(root),'$VIVE_ROOT')
    data = dict(format='failure-scope-peer-holdouts-v1',status='passed',source_revision=revision,
        core_tools_built_from=revision,native_observations=72,reference_observations=36,
        scope=SCOPE,public_admission=False,commands=[],observed=json.loads((directory/'observed.json').read_text()))
    for original in commands:
        row = deepcopy(original)
        row['argv'] = [norm(a) for a in row['argv']]
        row['stderr'] = norm(row['stderr'])
        if row['label']=='Core export':
            row['stdout_bytes'] = len(row.pop('stdout').encode())
        else:
            row['stdout'] = norm(row['stdout'])
        data['commands'].append(row)
    seen={}
    for number,row in enumerate(data['commands']):
        if row['label']=='interface':
            text=row['stdout']
            if text in seen:
                row['stdout_receipt_index']=seen[text]
                del row['stdout']
            else:
                seen[text]=number
    validate(data)
    return data


def validate(data):
    packet,wanted = expected()
    assert data['format']=='failure-scope-peer-holdouts-v1' and data['status']=='passed'
    assert data['scope']==SCOPE and data['public_admission'] is False
    assert re.fullmatch('[0-9a-f]{40}',data['source_revision'])
    assert data['source_revision']==data['core_tools_built_from']
    assert data['native_observations']==72 and data['reference_observations']==36
    commands=[]
    for original in data['commands']:
        row=deepcopy(original)
        if 'stdout_receipt_index' in row:
            index=row['stdout_receipt_index']
            assert row['label']=='interface' and 'stdout' not in row and 0<=index<len(commands)
            assert commands[index]['label']=='interface'
            row['stdout']=commands[index]['stdout']
        commands.append(row)
    actual={};builds={};reference_groups={};labels=defaultdict(int)
    for variant in packet['mutations']:
        groups={}
        for case in packet['cases']:
            if case['mutation']==variant:
                world=tuple(sorted(case['reference_world'].items()))
                groups.setdefault(world,[]).append(case)
        for number,members in enumerate(groups.values()):reference_groups[variant,number]=members
    for row in commands:
        label=row['label'];labels[label]+=1
        assert row['status']==0 and not row['stderr'] and row.get('outcome')!='timeout'
        argv=row['argv']
        if label=='compile native host':
            assert argv[:3] in (['gcc','-std=c11','-O2'],['clang-18','-std=c11','-O2'])
            assert argv[-5:]==['$RUNS/'+PurePosixPath(argv[-1]).parent.name,
                '$VIVE_ROOT/surface/tests/resources/stored-choice/lossless/host.c',
                '$VIVE_ROOT/surface/tests/resources/stored-choice/lossless/provider.c','-o',argv[-1]]
            assert argv[-1] not in builds
            builds[argv[-1]]=argv[0]
        elif label=='Core export':
            assert argv[:2]==['$VIVE_ROOT/core/.lake/build/bin/nativeC','export']
            folder=PurePosixPath(argv[2]).parent
            strategy=folder.name.split('-')[-1]
            assert argv[3:]==['observe' if strategy=='manual' else 'surface_export','vive_observe',
                '--trust-foreign-module','$VIVE_ROOT/core/bench/resource/escaping-choice/handles.vive',
                '--trust-foreign-module',str(folder/'provider.vive')]
            assert row['stdout_bytes']>0
        elif label=='Surface expansion':
            value=json.loads(row['stdout'])
            assert custody_checked(value['report']) and value['report']['public_admission'] is False
            assert argv[1]=='$VIVE_ROOT/surface/tests/resources/failure-scope/emit.py'
        elif label=='interface':
            assert argv[0]=='$VIVE_ROOT/core/.lake/build/bin/declarations'
            assert 'procedures' in json.loads(row['stdout'])
        elif label in ('physical host','reference'):
            if label=='physical host':
                assert len(argv)==1 and argv[0] in builds
                folder=PurePosixPath(argv[0]).parent
                variant,policy,strategy=folder.name.split('-')
                receiver=builds[argv[0]]
                cases=[case for case in packet['cases'] if case['mutation']==variant]
                assert row['stdin']==''.join(case['native_stdin']+'\n' for case in cases)
            else:
                assert argv[:3]==['$LEAN','--run','$VIVE_ROOT/surface/tests/resources/stored-choice/lossless/Trace.lean']
                folder=PurePosixPath(argv[3]).parent
                variant,policy,strategy=folder.parent.name.split('-')
                cases=reference_groups[variant,int(folder.name.removeprefix('reference-'))]
                receiver='reference'
                assert argv[4]==('observe' if strategy=='manual' else 'surface_export')
                assert row['stdin']==''.join(case['reference_stdin']+'\n' for case in cases)
            lines=row['stdout'].splitlines();assert len(lines)==len(cases)
            for case,line in zip(cases,lines,strict=True):
                key=(receiver,policy,strategy,case['id']);assert key not in actual
                actual[key]=line
        else:
            raise AssertionError('unrecognized replay command')
    assert actual==wanted
    viewed={}
    for row in data['observed']:
        key=tuple(row[k] for k in ('receiver','policy','strategy','case'))
        assert key not in viewed
        viewed[key]=row['stdout']
    assert viewed==actual
    assert dict(labels)=={'interface':24,'Surface expansion':24,'Core export':12,
                          'compile native host':24,'physical host':24,'reference':24}
    # The original independent author used different row keys/order. Compare by
    # the named input and treatment, never by assuming matching array positions.
    original={}
    for row in json.loads((HERE/'original-stdout.json').read_text()):
        case=next(c for c in packet['cases'] if c['mutation']==row['variant'] and
                  c['id']==f"{row['variant']}-flow-{row['flow']}-mask-{row['mask']}")
        key=(row['receiver'],row['policy'],row['strategy'],case['id'])
        assert key not in original
        original[key]=row['stdout']
    assert original==actual
