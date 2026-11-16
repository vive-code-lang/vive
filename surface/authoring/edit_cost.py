#!/usr/bin/env python3
"""Replay two complete-body selection formats under identical edit validation.

This development harness measures serialized context/request/response bytes.
It is not an agent study, a general text-patch tool or a Surface/Core comparison.
"""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from surface.tools.native_frontend import request as frontend_request
from surface.tools import edit

# Reuse all six source-pilot tasks; include small and large bodies without selection by score.
TASKS = [('triangle','solve','total = total + Total(i);','total = total + 0;'),
         ('difference','solve','a - b','b - a'),
         ('clamp','solve','10','5'),
         ('implication','solve','!a || b','a && b'),
         ('tariff','solve','(x - 5) * 3','(x - 5) * 4'),
         ('compose','inc','n + 1','n + 2')]


def serialized(value):
    return json.dumps(value, separators=(',', ':'), ensure_ascii=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    import tiktoken
    counters = {name:tiktoken.get_encoding(name) for name in ('o200k_base','cl100k_base')}
    report = {'status':'running','passed':False,'tasks':[],
              'git_base':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
              'source_paths':['surface/authoring/edit_cost.py','surface/authoring/surface/','surface/tools/edit.py'],
              'tiktoken_version':tiktoken.__version__}
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temp=args.report.with_suffix('.json.tmp'); temp.write_text(json.dumps(report,indent=2)+'\n'); temp.replace(args.report)
    save()
    try:
        with tempfile.TemporaryDirectory(prefix='vive-edit-cost-') as temp:
            for task, entry, old, new in TASKS:
                source=(ROOT/f'surface/authoring/surface/{task}.vive').read_text()
                start,end=edit.body_span(source,entry); before=source[start:end]
                assert old in before
                after=before.replace(old,new)
                rev=edit.revision(source.encode())
                context={'source':source,'revision':rev,'profile':'scalar-0'}
                requests={'named':{'op':'body','revision':rev,'entry':entry,'body':after},
                          'text':{'op':'text','revision':rev,'old':before,'new':after}}
                observations={}; results=[]
                for mode, request in requests.items():
                    path=Path(temp)/f'{task}-{mode}.vive'; path.write_text(source)
                    if mode=='named':
                        selected=request['entry']; body=request['body']
                    else:
                        # The control matches a complete function body, not arbitrary text.
                        outline=frontend_request('authoring-parse', path=path.name, source=source)
                        functions=edit.Module.from_outline(path, source, outline).functions
                        lines=edit.SourceLines(source)
                        candidates=[name for name, fn in functions.items() if fn.body_span is not None
                                    and source[slice(*lines.offsets(fn.body_span))]==request['old']]
                        assert len(candidates)==1
                        selected=candidates[0]; body=request['new']
                    response=edit.apply(path,selected,request['revision'],body)
                    assert response['status']=='applied'
                    results.append(path.read_bytes())
                    parts={'context':serialized(context),'request':serialized(request),'response':serialized(response)}
                    counts={name:{part:len(encoder.encode(text)) for part,text in parts.items()}
                            for name,encoder in counters.items()}
                    for count in counts.values(): count['total']=sum(count.values())
                    observations[mode]={'request':request,'response':response,'tokens':counts}
                assert results[0]==results[1]==(source[:start]+after+source[end:]).encode()
                report['tasks'].append({'id':task,'context':context,'observations':observations})
                save()
        report['ratios']={name:{'median_named_text':statistics.median(
            row['observations']['named']['tokens'][name]['total']/row['observations']['text']['tokens'][name]['total']
            for row in report['tasks'])} for name in counters}
        report.update(status='passed',passed=True,limitations=[
            'Development format replay, not independently authored or held-out agent work.',
            'Both controls use the same complete-body validator and atomic writer; text is not a general patch operation.',
            'Counts include serialized complete source context, request and actual response, including source revisions.',
            'Tool schemas, transport framing, reasoning, retries and context retrieval commands are excluded.',
            'Both sides edit Surface; this does not measure the required Surface/Core or whole-agent ratio.',
            'Native behavior is separately checked for the composed-helper edit, not all six modified algorithms.',
            'No new production JSON editing protocol or source syntax is established.'])
        save(); print(json.dumps(report['ratios'])); return 0
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error)); save(); raise


if __name__=='__main__':
    raise SystemExit(main())
