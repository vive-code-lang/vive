#!/usr/bin/env python3
"""Pure frozen packet controls; Git object reads precede the Popen prohibition."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from types import ModuleType
from unittest.mock import patch

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE='surface/tests/pattern-in-scope/'
BASE='6e5e919bb606f3e077a5bf39064daff8a24f441d'
ADD='e7a1f0930b4b80114d247baf059f9fe0b2097466'
HELPER='ce8f679340fcfc4578ff39afe102248c9376bd9c'
CODEC='surface/tests/resources/count-iteration/scopes/runtime_codecs.py'
LOCAL=Path(__file__).resolve().parent


def need(v,m):
    if not v:raise ValueError(m)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def same(a,b,m):
    need(json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False),m)


def decode(raw):
    def fields(pairs):
        result={}
        for key,value in pairs:
            need(key not in result,'duplicate JSON key');result[key]=value
        return result
    def invalid(value):raise ValueError('noninteger JSON number '+str(value))
    return json.loads(raw,object_pairs_hook=fields,parse_float=invalid,parse_constant=invalid)


def loaded(raw,name,path):
    need(name not in sys.modules,'module reused')
    value=ModuleType(name);value.__file__=str(path);sys.modules[name]=value
    exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=sys.flags.optimize),value.__dict__)
    return value


def main():
    p=argparse.ArgumentParser();p.add_argument('--output',required=True,type=Path);a=p.parse_args()
    a.output.mkdir(mode=0o700,parents=False,exist_ok=False)
    report=dict(status='running-pure-packet-checks',reader_optimize=sys.flags.optimize,Git_reads=[],checks=[],failures=[],
                target_actors=0,source_imports=[],limits='Pure grouping/codec/inventory/refusal controls; not compiler/provider or target admission.')
    def save():(a.output/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    save();frozen={};protected={}
    def fixed(pin,path):
        if (pin,path) in frozen:return frozen[(pin,path)]
        argv=['git','show',pin+':'+path]
        done=subprocess.run(argv,cwd=ROOT,capture_output=True,timeout=60)
        report['Git_reads'].append(dict(argv=argv,cwd=str(ROOT),returncode=done.returncode,
            stdout_bytes=len(done.stdout),stdout_blob=blob(done.stdout),stderr=done.stderr.decode()))
        save();need(done.returncode==0 and done.stderr==b'','Git object read failed')
        raw=(ROOT/path).read_bytes();need(raw==done.stdout,'current frozen input differs: '+path)
        frozen[(pin,path)]=raw;protected[path]=blob(raw)
        return raw
    try:
        fixtures=[decode(fixed(pin,HERE+name)) for pin,name in [(BASE,'cases.json'),(BASE,'api.json'),
            (ADD,'additions/cases.json'),(ADD,'additions/api.json'),(BASE,'refusals.json'),(ADD,'additions/admission.json')]]
        base,api,add,addapi,refused,admissions=fixtures
        for rows,pin in [(base['sources'].values(),BASE)]:
            for by_policy in rows:
                for relative in by_policy.values():fixed(pin,HERE+relative)
        for shape in add['shapes']:
            for by_treatment in shape['sources'].values():
                for relative in by_treatment.values():fixed(ADD,HERE+relative)
        for row in refused['cases']:fixed(BASE,HERE+row['source'])
        for row in admissions['cases']:
            for relative in row['sources'].values():fixed(ADD,HERE+relative)
        codec_raw=fixed(HELPER,CODEC)
        packet_raw=(LOCAL/'packet.py').read_bytes();report['packet_source_blob']=blob(packet_raw)
        report['frozen_inputs']=[dict(pin=pin,path=path,bytes=len(raw),blob=blob(raw)) for (pin,path),raw in frozen.items()]
        save()
        with patch('subprocess.Popen',side_effect=AssertionError('pure packet tests launched a process')) as blocked:
            codec=loaded(codec_raw,'_pure_inside_scope_codec',ROOT/CODEC)
            packet=loaded(packet_raw,'_pure_inside_scope_packet',LOCAL/'packet.py')
            original_plans={}
            def positive(label):
                before=deepcopy(fixtures)
                groups=packet.groups(base,api,add,addapi,same,need,codec)
                same(fixtures,before,'pure packet grouping mutated frozen inputs')
                same([len(groups),len({g['source'] for g in groups}),sum(len(g['rows']) for g in groups),len(groups)*2,
                      sum(len(g['rows'])*2 for g in groups),sum(len(g['rows'])*4 for g in groups),len(groups)*4],
                     [40,34,176,80,352,704,160],'complete manual inventory')
                for variant in (False,True):
                    neighbors=packet.refusals(refused,admissions,variant)
                    same(len(neighbors),16 if variant else 15,'refusal inventory')
                    labels=packet.actor_labels(groups,neighbors,variant)
                    same(len(labels),2612 if variant else 2607,'exact actor inventory')
                    same(len(set(labels)),len(labels),'duplicate actor label')
                    # An independent formula partitions target actor kinds.
                    same(sum(x.endswith('-export') for x in labels),80,'C export count')
                    same(sum('-denial-' in x for x in labels),240,'foreign grant refusal count')
                    same(sum(x.endswith('-build') for x in labels),160,'owned native build count')
                    if variant not in original_plans:
                        original_plans[variant]=deepcopy(labels)
                        raw=(json.dumps(labels,indent=2)+'\n').encode();name='plan-'+str(len(labels))+'.json'
                        (a.output/name).write_bytes(raw)
                        report.setdefault('exact_plans',[]).append(dict(path=name,bytes=len(raw),blob=blob(raw),variant=variant))
                    else:same(labels,original_plans[variant],'immediate restored exact actor plan differs')
                report['checks'].append(dict(label=label,outcome='passed',groups=40,Sources=34,grouped_histories=176,
                    units=80,Reference=352,native=704,owned_ELFs=160,actors=[2607,2612],refusals=[15,16]))
                save()
            positive('initial-unchanged-positive')
            failures=[];report['failures']=failures
            mutations=[
                ('duplicate-base-history',lambda f:f[0]['cases'].__setitem__(1,deepcopy(f[0]['cases'][0])),'base16 inventory'),
                ('missing-additive-history',lambda f:f[2]['cases'].pop(),'additive20/7 inventory'),
                ('duplicate-additive-API-shape',lambda f:f[3]['shapes'].append(deepcopy(f[3]['shapes'][0])),'additive API shape inventory'),
                ('malformed-boolean-input',None,'public input word'),
                ('duplicate-admission-neighbor',lambda f:f[5]['cases'].append(deepcopy(f[5]['cases'][0])),'admission neighbor inventory'),
            ]
            for label,mutate,cause in mutations:
                changed=deepcopy(fixtures)
                if mutate is None:
                    row=changed[0]['cases'][0];row['inputs']=[False];row['native_arguments'][0]=False
                    for expected in row['expected'].values():expected['reference']['inputs']=[False]
                else:mutate(changed)
                before=json.dumps(fixtures,sort_keys=True).encode();after=json.dumps(changed,sort_keys=True).encode()
                (a.output/(label+'.before.json')).write_bytes(before+b'\n')
                (a.output/(label+'.after.json')).write_bytes(after+b'\n')
                fault=dict(label=label,expected_cause=cause,before_blob=blob(before),changed_blob=blob(after))
                try:
                    groups=packet.groups(*changed[:4],same,need,codec)
                    packet.refusals(changed[4],changed[5],False)
                except ValueError as error:
                    fault.update(outcome='refused',actual_cause=str(error))
                    if cause not in str(error):failures.append(label+': wrong refusal '+str(error))
                except BaseException as error:
                    fault.update(outcome='unexpected-error',actual_cause=type(error).__name__+': '+str(error));failures.append(label+': unexpected error')
                else:
                    fault['outcome']='unexpected-acceptance';failures.append(label+': accepted malformed packet')
                if failures and 'first_failure' not in report:
                    report['first_failure']=dict(type='PureControlFailure',message=failures[0])
                report['checks'].append(fault);save()
                # Original arguments are untouched; immediate positive uses all
                # complete frozen data, not the mutated offer.
                positive(label+'-immediate-restored-positive')
            same(blocked.call_count,0,'Popen was attempted in pure tests')
            need(not any(n.startswith('surface.compiler') for n in sys.modules),'compiler module imported')
            need((LOCAL/'packet.py').read_bytes()==packet_raw,'private packet source changed during pure check')
            for path,expected in protected.items():same(blob((ROOT/path).read_bytes()),expected,'frozen current input changed')
            report['subprocess_Popen_attempts_under_guard']=blocked.call_count
            report['protected_frozen_current_files']=len(protected)
            report['frozen_inputs_unchanged']=True
            report['failures']=failures
            need(not failures,'; '.join(failures))
        report['status']='passed-pure-packet-inventory-and-corruption-controls';save()
        print('passed-pure-packet-inventory-and-corruption-controls');return 0
    except BaseException as error:
        report['status']='failed-pure-packet-checks';report.setdefault('first_failure',dict(type=type(error).__name__,message=str(error)))
        save();raise


if __name__=='__main__':raise SystemExit(main())
