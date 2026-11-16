#!/usr/bin/env python3
"""Test-only access to the internal standalone loader; no normal CLI flag."""
import argparse
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools.authored_source import Graph
from surface.tools import context, edit


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--provider',required=True,type=Path)
    p.add_argument('--interface',required=True,type=Path)
    p.add_argument('--action',choices=('check','api','context','inline','shared','qualify','boundaries'),default='qualify')
    p.add_argument('--normal',action='store_true')
    args=p.parse_args()
    try:
        path=args.source.resolve()
        interface=json.loads(args.interface.read_text())
        library=Provider(args.provider,interface,path.parent)
        checked=load(path,library,experimental_failure_scopes=not args.normal)
        source=path.read_text()
        if args.action=='check':
            result=dict(status='experimental-loader-checked',report=checked.observation['failure_scope_report'])
        elif args.action=='api':
            result=checked.api('run')
        elif args.action=='context':
            result=context.inspect(path,'run',library=library,experimental_failure_scopes=not args.normal)
        elif args.action in ('inline','shared'):
            text,mapping=export(checked,'run',calls=args.action)
            (path.parent/(args.action+'.vive')).write_text(text)
            result=dict(status='experimental-loader-emitted',mappings=mapping)
        elif args.action=='boundaries':
            graph=Graph(path,path.read_bytes(),experimental_failure_scopes=not args.normal)
            changed=source.replace('using replace','using keep')
            assert changed!=source
            try:
                path.write_text(changed)
                try:graph.selection('run',library)
                except Diagnostic as error:
                    assert error.code=='S_STALE'
                    stale=error.record()
                else:raise AssertionError('stale graph was accepted')
            finally:path.write_text(source)
            prospective=load(path,library,source=changed,experimental_failure_scopes=not args.normal)
            assert export(prospective,'run')[0] != export(checked,'run')[0]
            assert path.read_text()==source
            try:edit.apply(path,'run','0'*40,'{ return Err(2); }')
            except (Diagnostic,edit.EditError) as error:
                refusal=error.code
            else:raise AssertionError('resource edit was published without provider validation')
            assert path.read_text()==source
            result=dict(status='boundaries-checked',stale=stale,override_api=prospective.api('run'),
                        editor_refusal=refusal,source_unchanged=True)
        else:
            direct=load(path,library,source=source,experimental_failure_scopes=True,isolated_failure_scopes=True)
            emitted={}
            for strategy in ('inline','shared'):
                output=export(checked,'run',calls=strategy)
                control=export(direct,'run',calls=strategy)
                assert output==control
                (path.parent/(strategy+'.vive')).write_text(output[0])
                emitted[strategy]=dict(core_lines=len(output[0].splitlines()),mappings=len(output[1]))
            contexts={mode:context.inspect(path,'run',library=library,output_format=mode,
                       experimental_failure_scopes=not args.normal) for mode in ('structured','source','auto')}
            assert contexts['source']['files']=={path.name:source}
            assert len({value['revision'] for value in contexts.values()})==1
            assert all(value['experimental']==(not args.normal) and value['public_admission']==args.normal for value in contexts.values())
            assert checked.api('run')==direct.api('run')
            result=dict(status='experimental-loader-qualified',api=checked.api('run'),contexts=contexts,
                        emitted=emitted,report=checked.observation['failure_scope_report'],source_unchanged=path.read_text()==source)
        print(json.dumps(result))
        return 0
    except Diagnostic as error:
        print(json.dumps(dict(status='rejected',diagnostic=error.record())))
        return 2


if __name__=='__main__':
    raise SystemExit(main())
