#!/usr/bin/env python3
"""Count qualified nested clients, their common provider and visible context."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from surface.authoring.operations.count import pinned, read
from surface.authoring.operations.context_cards import LIMITS, TABLE_LEGEND, select, tabulate, untabulate
from surface.tests.operations.settlement.evidence import validate

RESULTS=ROOT/'docs/spec/results'
PREFIX='surface/tests/operations/settlement/'


def replay(profile):
    base=read(RESULTS/profile['base_report'])
    result={**base,**profile['replace_top_level']}
    replacements=profile.get('replace_command_fields',{})
    assert set(replacements)<={c['label'] for c in base['commands'] if c['label'].endswith('-export')}
    for fields in replacements.values():assert set(fields)=={'stdout_bytes'}
    result['commands']=[{**c,**replacements.get(c['label'],{})} for c in base['commands']]
    return result


def main():
    if not __debug__:raise SystemExit('accounting requires assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--named-results',action='store_true',help='count the independently qualified explicit result-header candidate')
    parser.add_argument('--result-row',action='store_true',help='count the independently qualified canonical result row')
    parser.add_argument('--provider-scoped',action='store_true',help='count qualified lexical calls in one checked provider')
    args=parser.parse_args();assert tiktoken.__version__=='0.12.0'
    if sum((args.named_results,args.result_row,args.provider_scoped))>1:parser.error('select one result profile')
    changes=subprocess.check_output(['git','status','--porcelain','--','surface/authoring/operations'],cwd=ROOT,text=True).splitlines()
    assert not changes,'commit the accounting method before retaining results'
    runtime=('surface-provider-scope-runtime.json' if args.provider_scoped else
             'surface-result-row-runtime.json' if args.result_row else
             'surface-named-result-runtime.json' if args.named_results else 'surface-nested-source-runtime.json')
    recorded=read(RESULTS/runtime)['profiles']
    encodings={name:tiktoken.get_encoding(name) for name in ('cl100k_base','o200k_base')}
    tasks=[]
    for name in ('inferred','explicit','generation','ambient'):
        generation,ambient=name=='generation',name=='ambient'
        profile=next(p for p in recorded if p['source']==name and not p.get('ambient_refusal',False))
        surface=replay(profile);validate(surface,planned=True,generation=generation,ambient=ambient,source=name,named_results=args.named_results,result_row=args.result_row,provider_scoped=args.provider_scoped)
        core_report=('surface-operation-ambient-control.json' if ambient else
                     'surface-settlement-generation.json' if generation else 'surface-settlement-runtime.json')
        core=read(RESULTS/core_report);validate(core,generation=generation,ambient=ambient)
        assert surface['observations']==core['observations'],'finite receivers differ'
        pins={'surface':surface['source_revision'],'core':core['source_revision']}
        fixture=PREFIX+('generation/' if generation else '')
        client_paths={'surface':PREFIX+'nested/source/'+('scoped/' if args.provider_scoped else 'row/' if args.result_row else 'named/' if args.named_results else '')+name+'.vive',
                      'core':PREFIX+('nested/ambient/' if ambient else 'generation/' if generation else '')+'direct.vive'}
        clients={side:pinned(pin,client_paths[side]) for side,pin in pins.items()}
        bridge_path=fixture+'forward.vive.inc'
        bridges={side:pinned(pin,bridge_path) for side,pin in pins.items()}
        assert bridges['surface']==bridges['core'] and bridges['surface'].count('call finish ')==1
        bridges['surface']=bridges['surface'].replace('call finish ','call surface_finish ')
        common_paths=dict(provider='core/bench/resource/owned-read/protocol.vive',driver=fixture+'driver.vive.inc',
                          observer=fixture+'observer.c',oracle=fixture+'cases.json')
        if generation:common_paths['provider_helper']=fixture+'provider.vive.inc'
        if ambient:common_paths['provider_helper']=PREFIX+'nested/ambient/provider.vive.inc'
        common={}
        for role,path in common_paths.items():
            a,b=(pinned(pin,path) for pin in pins.values())
            assert a==b,'changed common '+role+' needs deliberate review'
            common[role]=a
        metadata=json.loads(next(c['stdout'] for c in surface['commands'] if c['label']=='baseline-provider-query'))
        operations=['late_ack','recycle','close_ready']
        if generation:operations.append('fixture_read_generation')
        if ambient:operations.append('fixture_measure_root')
        chosen=select(metadata,operations);table=tabulate(chosen);assert untabulate(table)==chosen
        contexts={kind:dict(scope='ordinary custody declarations',limits=LIMITS,declaration_query=value)
                  for kind,value in [('full_json',metadata),('selected_json',chosen),('selected_table',table)]}
        contexts['selected_table']['legend']=TABLE_LEGEND
        counts={}
        for codec,encoding in encodings.items():
            count=lambda text:len(encoding.encode(text,disallowed_special=()))
            inventory={role:count(text) for role,text in common.items()}
            provider=inventory['provider']+inventory.get('provider_helper',0)
            sides={side:dict(client=count(clients[side]),bridge=count(bridges[side])) for side in pins}
            for side in sides.values():
                side['including_provider']=side['client']+provider
                side['including_receiver_sources']=side['including_provider']+side['bridge']+inventory['driver']
            context_counts={kind:count(json.dumps(value,separators=(',',':'),ensure_ascii=False)) for kind,value in contexts.items()}
            ratios={key:sides['surface'][key]/sides['core'][key] for key in ('client','including_provider','including_receiver_sources')}
            with_context={kind:{side:sides[side]['client']+total for side in pins} for kind,total in context_counts.items()}
            counts[codec]=dict(sides=sides,common_inventory=inventory,surface_over_core=ratios,
                               common_context=context_counts,client_plus_context=with_context,
                               context_ratios={kind:v['surface']/v['core'] for kind,v in with_context.items()})
        tasks.append(dict(source=name,source_revisions=pins,client_paths=client_paths,bridge_path=bridge_path,
                          surface_bridge_edit='call finish -> call surface_finish',common_paths=common_paths,
                          operations=operations,core_report=core_report,counts=counts))
    report=dict(status='counted-after-independent-execution',
        source_form='lexical checked-provider result row' if args.provider_scoped else 'canonical named result row' if args.result_row else 'explicit named result frame' if args.named_results else 'positional research control',
        accounting_revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        protocol='surface/authoring/operations/SETTLEMENT.md',tokenizer='tiktoken '+tiktoken.__version__,
        tasks=tasks,minimum_gate_established=False,whole_agent_cost='unmeasured',public_nested_source_admitted=False,
        limitations=[
            'Four correlated development pairs; not held-out tasks or a model trial.',
            'Every source byte, import and comment is counted; each file is tokenized separately.',
            'Provider/helper, receiver bridge/driver and observer/oracle costs remain visible.',
            'Context formats are offline materializations of actual full-query receipts, offered equally to both sides.',
            'Context subtotals omit requests, tool envelopes, teaching, reasoning, repairs and failures; they are not total agent cost.',
            'Core builtins, compiler/runtime implementation and physical asynchronous adapters are outside these task-source subtotals.',
            'No unlimited reuse/cache assumption, public admission, runtime or deployment-size conclusion follows.'])
    args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps([dict(source=t['source'],counts={k:dict(client=v['sides'],ratios=v['surface_over_core'],context_ratios=v['context_ratios'])
                         for k,v in t['counts'].items()}) for t in tasks],indent=2))


if __name__=='__main__':main()
