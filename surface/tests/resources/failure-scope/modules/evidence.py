"""Lossless receipt interning and independent finite-history completeness checks."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import re

from .check import HERE, ROOT, native, reference, scopes
from . import fixtures

standalone=importlib.import_module('surface.tests.resources.failure-scope.evidence')
FIELDS=('source_files','api','report','mappings')


def expand(data):
    assert data['format'] in ('module-failure-scope-receipts-v1','module-failure-scope-normal-receipts-v1')
    result=deepcopy(data);result.pop('format');pools=result.pop('surface_pool')
    for row in result['surface']:
        for field in FIELDS:
            index=row.pop(field+'_receipt')
            assert type(index) is int and 0<=index<len(pools[field])
            row[field]=deepcopy(pools[field][index])
    result['commands']=list(standalone.receipts(result).values())
    for row in result['commands']:row.pop('stdout_receipt',None)
    return result


def archive(report, *, normal=False):
    validate(report,normal=normal)
    data=deepcopy(report);data['format']='module-failure-scope-normal-receipts-v1' if normal else 'module-failure-scope-receipts-v1'
    data['surface_pool']={field:[] for field in FIELDS}
    for row in data['surface']:
        for field in FIELDS:
            value=row.pop(field);pool=data['surface_pool'][field]
            if value not in pool:pool.append(value)
            row[field+'_receipt']=pool.index(value)
    seen={}
    for row in data['commands']:
        if row['label'].endswith('-declarations'):
            text=row['stdout']
            if text in seen:row['stdout_receipt']=seen[text];row.pop('stdout')
            else:seen[text]=row['label']
    assert expand(data)==report
    return data


def validate(record, *, normal=False):
    if 'format' in record:record=expand(record)
    assert record['status']=='passed' and record['source_dirty'] is False
    assert record['public_admission'] is normal
    assert record['qualification_route']==('normal-module-failure-scopes-v1' if normal else 'internal-module-failure-scopes-v1')
    assert re.fullmatch('[0-9a-f]{40}',record['source_revision'])
    assert record['source_revision']==record['core_tools_built_from']
    commands=standalone.receipts(record)
    for name,row in commands.items():
        assert 'outcome' not in row
        if name.startswith('public-') and not normal and record.get('surface_frontend') != 'lean':
            assert row['exit_code']==2 and not row['stdout']
            assert json.loads(row['stderr'])['diagnostic']['code']=='S_SCOPE'
        else:
            assert row['exit_code']==0 and not row['stderr']
            if record.get('surface_frontend') == 'lean' and name.startswith('public-'):
                public=json.loads(row['stdout'])
                if name.endswith('-check'):assert public['status']=='checked'
                else:assert set(public['functions'])=={'run','mirrored'}
    assert {n for n in commands if n.startswith('public-')}=={
        'public-'+policy+'-'+command for policy in ('keep','replace') for command in ('check','api')}
    policies,_=scopes.corpus();seen=set();totals={'native':0,'reference':0};surface=set()
    for row in record['runs']:
        policy,strategy=row['policy'],row['strategy']
        assert strategy in ('inline','shared','core')
        cases={c['id']:c for c in policies[policy]}
        assert len(set(row['cases']))==len(row['cases'])
        selected=[cases[name] for name in row['cases']]
        subject=policy+'-'+strategy
        if row['receiver']=='native':
            variant,mode=row['provider'],row['mode'];assert mode in native.MODES
            expected=[c['expected'] for c in selected]
            label=subject+'-'+variant+'-'+mode
            observed=[native.decode(line) for line in commands[label+'-run']['stdout'].splitlines()]
            directory='$RUNS/native/'+subject+'-'+variant
            assert commands[label+'-build']['argv'][:2+len(native.MODES[mode])]==[
                'clang-18','-std=c11',*native.MODES[mode]]
            assert commands[label+'-run']['argv']==[directory+'/'+mode]
            assert all((scopes.BAD if c.get('provider_variant')==scopes.BAD else 'original')==variant for c in selected)
            location='native/'+subject+'-'+variant
        else:
            assert row['receiver']=='reference';mode='reference';label=subject+'-'+row['environment']
            expected=[reference.expected_reference(c) for c in selected]
            observed=[reference.decode_reference(line) for line in commands[label+'-reference']['stdout'].splitlines()]
            location='reference/'+subject+'-'+row['environment']
        if strategy!='core':surface.add(('$RUNS/'+location+'/surface/entry.vive',policy,strategy))
        assert row['observations']==observed==expected
        for case in selected:
            key=(row['receiver'],policy,strategy,mode,case['id']);assert key not in seen;seen.add(key)
        totals[row['receiver']]+=len(selected)
    wanted={(receiver,policy,strategy,mode,c['id']) for policy,cases in policies.items()
        for strategy in ('inline','shared','core') for c in cases
        for receiver,modes in [('native',native.MODES),('reference',['reference'])] for mode in modes}
    assert seen==wanted
    frozen=json.loads((HERE/'cases.json').read_text())
    for kind in totals:assert totals[kind]==record[kind+'_observations']==frozen['expected_'+kind+'_observations']
    actual={(r['path'],r['policy'],r['strategy']) for r in record['surface']}
    assert len(record['surface'])==len(actual) and actual==surface
    for row in record['surface']:
        policy=row['policy'];assert row['strategy'] in ('inline','shared')
        assert row['source_files']=={'entry.vive':fixtures.ENTRY,'worker.vive':fixtures.worker(policy),
            'mirror.vive':fixtures.worker('keep' if policy=='replace' else 'replace','mirror')}
        assert row['report']['module_scope'] and standalone.custody_checked(row['report'])
        assert row['report']['experimental'] is not normal and row['report']['public_admission'] is normal
        assert row['report']['marked_owners']==4
        assert any(m.get('source')=='worker.vive' for m in row['mappings'])
        for mapping in row['mappings']:
            lines=row['source_files'][mapping['source']].splitlines()
            assert 0<mapping['line']<=len(lines) and 0<mapping['column']<=len(lines[mapping['line']-1])
        if normal:
            directory=row['path'].removesuffix('/surface/entry.vive')
            label=directory.rsplit('/',1)[-1]+'-normal-emit'
            assert commands[label]['argv'][1]=='emit-core-export'
            assert commands[label]['argv'][-2:]==['--output',directory+'/emitted.vive']


def validate_controls(record, *, normal=False):
    contract=json.loads((HERE/'cases.json').read_text())['admitted_mutation_controls']
    assert record['status']=='passed' and record['source_dirty'] is False
    if normal:
        assert record['public_admission'] is True
        assert record['qualification_route']=='normal-module-policy-controls-v1'
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',record[key])
    receipts=standalone.receipts(record)
    assert all(c['exit_code']==0 and not c['stderr'] for c in receipts.values())
    policies,_=scopes.corpus();seen=set();totals={'native':0,'reference':0}
    for row in record['runs']:
        intended,authored=row['intended'],row['authored']
        assert {'intended':intended,'authored':authored} in contract['policies']
        assert row['cases']==contract['cases']
        cases={p:{c['id']:c for c in policies[p]} for p in (intended,authored)}
        kind,mode=row['receiver'],row['mode'];assert kind in totals
        def observed(policy):
            return [cases[policy][name]['expected'] if kind=='native' else
                    reference.expected_reference(cases[policy][name]) for name in row['cases']]
        assert row['observations']==observed(authored)
        assert row['intended_observations']==observed(intended)
        assert all(a!=b for a,b in zip(row['observations'],row['intended_observations']))
        prefix=intended+'-as-'+authored+'-'+kind
        if normal:assert receipts[prefix+'-normal-emit']['argv'][1]=='emit-core-export'
        assert receipts[prefix+'-admit']['argv'][1]=='check'
        if kind=='native':
            assert mode in native.MODES
            assert receipts[prefix+'-'+mode+'-build']['argv'][:2+len(native.MODES[mode])]==[
                'clang-18','-std=c11',*native.MODES[mode]]
            actual=[native.decode(line) for line in receipts[prefix+'-'+mode+'-run']['stdout'].splitlines()]
        else:
            assert mode=='scripted'
            actual=[reference.decode_reference(line) for line in receipts[prefix+'-run']['stdout'].splitlines()]
        assert actual==row['observations']
        key=(intended,authored,kind,mode);assert key not in seen;seen.add(key)
        totals[kind]+=len(actual)
    assert seen=={(m['intended'],m['authored'],kind,mode) for m in contract['policies']
        for kind,modes in [('native',native.MODES),('reference',['scripted'])] for mode in modes}
    for kind in totals:assert totals[kind]==record[kind+'_observations']==contract['expected_'+kind+'_observations']


def validate_edit_runtime(record):
    case=json.loads((HERE/'public-cases.json').read_text())['root_edit']
    assert record['status']=='passed' and record['source_dirty'] is False
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',record[key])
    receipts=standalone.receipts(record)
    assert all(c['exit_code']==0 and not c['stderr'] for c in receipts.values())
    seen=set();totals={'native':0,'reference':0}
    for row in record['runs']:
        policy,strategy,kind,stage,mode=(row[k] for k in ('policy','strategy','receiver','stage','mode'))
        assert row['observations']==[case[kind+'_'+stage]]
        key=(policy,strategy,kind,stage,mode);assert key not in seen;seen.add(key)
        label='-'.join((policy,strategy,kind,stage))
        assert receipts[label+'-emit']['argv'][1]=='emit-core-export'
        assert receipts[label+'-admit']['argv'][1]=='check'
        if kind=='native':
            assert mode in native.MODES
            assert receipts[label+'-'+mode+'-build']['argv'][:2+len(native.MODES[mode])]==[
                'clang-18','-std=c11',*native.MODES[mode]]
            observed=[native.decode(line) for line in receipts[label+'-'+mode+'-run']['stdout'].splitlines()]
        else:
            assert kind=='reference' and mode=='scripted'
            observed=[reference.decode_reference(line) for line in receipts[label+'-run']['stdout'].splitlines()]
        assert observed==row['observations'];totals[kind]+=len(observed)
    assert seen=={(p,s,k,t,m) for p in ('replace','keep') for s in ('inline','shared')
        for t in ('before','after') for k,modes in [('native',native.MODES),('reference',['scripted'])] for m in modes}
    edits=set()
    for row in record['edits']:
        key=(row['policy'],row['strategy'],row['receiver']);assert key not in edits;edits.add(key)
        label='-'.join((*key,'after'))
        assert row['one_root_body_only']
        assert row['inspection']==json.loads(receipts[label+'-inspect']['stdout'])
        assert row['application']==json.loads(receipts[label+'-apply']['stdout'])
        assert row['inspection']['validation']=='surface-check-passed'
        assert row['application']['status']=='applied'
        assert row['inspection']['core_admission']==row['application']['core_admission']=='not-run'
        assert row['inspection']['revision']!=row['application']['revision']
    assert edits=={(p,s,k) for p in ('replace','keep') for s in ('inline','shared') for k in totals}
    for k in totals:assert totals[k]==record[k+'_observations']==case['execution_counts'][k]


def validate_peer(record):
    assert record['status']=='passed' and record['source_dirty'] is False
    for key in ('source_revision','core_tools_built_from'):assert re.fullmatch('[0-9a-f]{40}',record[key])
    checks=record['source_checks']
    assert [r['case'] for r in checks]==['live-through-alias','conditional-live-through-alias','close-before-alias']
    for row in checks[:2]:
        assert row['diagnostic']['code']=='S_RESOURCE'
        assert 'acquiring another owner' in row['diagnostic']['message']
    assert standalone.custody_checked(checks[-1]['scope']) and checks[-1]['scope']['public_admission']
    assert not checks[-1]['scope']['experimental']
    commands=record['commands'];assert all(c['exit_code']==0 and not c['stderr'] for c in commands)
    assert len(commands)==7
    assert Path(commands[0]['argv'][0]).name=='declarations'
    assert Path(commands[1]['argv'][0]).name=='vive' and commands[1]['argv'][1]=='check'
    assert Path(commands[2]['argv'][0]).name=='nativeC' and commands[2]['stdout_bytes']>0
    for index,compiler,required in [(3,'clang',['-O3','-flto','-fuse-ld=gold']),
                                     (5,'gcc',['-fsanitize=address,undefined'])]:
        assert all(flag in commands[index]['argv'] for flag in required)
        actual=commands[index+1]['stdout']
        assert actual==record['observations'][compiler]==(HERE/'peer-relay/observed'/(compiler+'-physical.log')).read_text()
        assert len(actual.splitlines())==8
