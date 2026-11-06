#!/usr/bin/env python3
"""Restrict already emitted For artifacts; never performs an optimization.

The baseline must be a separately qualified ordinary Surface emission with its
actual Source map. This checks exact artifact differences only, not dominance,
call-write isolation, range facts, ownership, Core admission or native behavior.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import re

MAX_DOMAIN=4294967295

class Unsupported(ValueError):pass

def require(value,message):
    if not value:raise Unsupported(message)

def decode(text):
    def pairs(items):
        result={}
        for key,value in items:
            require(key not in result,'duplicate map key '+key);result[key]=value
        return result
    def bad(value):raise Unsupported('noninteger JSON number '+value)
    return json.loads(text,object_pairs_hook=pairs,parse_float=bad,parse_constant=bad)

def same(a,b,message):
    require(json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False),message)

def for_positions(source):
    """Bounded lexical recognition for these standalone, string-free fixtures."""
    require(type(source) is str and '\r' not in source and '/*' not in source,'unsupported Source text/comment syntax')
    positions={}
    for number,line in enumerate(source.splitlines(),1):
        line=line.split('//',1)[0]
        require('"' not in line and "'" not in line,'Source strings outside artifact profile')
        for match in re.finditer(r'\bfor\s+([A-Za-z_][A-Za-z_0-9]*)\s+in\s+0\s*\.\.',line):
            positions[(number,match.start()+1)]=(number,match.start(1)+1)
    require(positions,'no explicit structured For in supplied Source')
    return positions

def mapping(map_value,lines):
    require(type(map_value) is dict and type(map_value.get('source')) is str and map_value['source'],'missing actual map Source identity')
    require(type(map_value.get('mappings')) is list,'missing actual mappings')
    by_line={};previous=0
    for row in map_value['mappings']:
        require(type(row) is dict and set(row)<={'core_line','line','column','source'} and {'core_line','line','column'}<=set(row),'unsupported map row')
        require(all(type(row[k]) is int and row[k]>0 for k in ('core_line','line','column')),'invalid actual map coordinate')
        require(previous<row['core_line']<=len(lines),'map order, duplicate or out-of-product coordinate')
        require('source' not in row or row['source']==map_value['source'],'multi-Source graphs outside standalone artifact profile')
        by_line[row['core_line']]=row;previous=row['core_line']
    return by_line

def classify(baseline_core,baseline_map,source):
    require(type(baseline_core) is str and baseline_core.endswith('\n') and '\r' not in baseline_core,'expected complete LF Core text')
    lines=baseline_core.splitlines(keepends=True);text=[line.strip() for line in lines]
    marks=mapping(baseline_map,lines);positions=for_positions(source)
    procedures=[];current=None
    for index,line in enumerate(text):
        match=re.match(r'(?:private )?proc ([A-Za-z_][A-Za-z_0-9]*)\b',line)
        if match:
            require(current is None,'nested Core procedure');current=(match[1],index)
        elif line=='end' and current:
            procedures.append((*current,index));current=None
    require(current is None and procedures,'missing or incomplete emitted procedures')
    def at(index,position):
        row=marks.get(index+1)
        return row is not None and (row['line'],row['column'])==position
    def unmapped(index):return index+1 not in marks
    sites=[];mapped_adds=[]
    for name,start,end in procedures:
        labels={}
        for index in range(start+1,end):
            if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*:',text[index]):
                label=text[index][:-1];require(label not in labels,'duplicate procedure label');labels[label]=index
        for index in range(start+1,end):
            row=marks.get(index+1)
            if row is None or (row['line'],row['column']) not in positions:continue
            if text[index].startswith('add '):mapped_adds.append(index)
            match=re.fullmatch(r'add (v\d+) \1 1',text[index])
            if not match:continue
            require(index>=start+2 and index+3<end,'truncated For latch')
            induction=match[1];position=(row['line'],row['column'])
            guard=re.fullmatch(r'le '+induction+r' ([0-9]+) else ([A-Za-z_][A-Za-z_0-9]*)',text[index+1])
            require(guard is not None,'For unit add lacks its exact post-add domain guard')
            maximum,trap=int(guard[1]),guard[2]
            require(0<=maximum<=MAX_DOMAIN and trap in labels,'unsupported guard cap/trap')
            back=re.fullmatch(r'jump ([A-Za-z_][A-Za-z_0-9]*)',text[index+2])
            require(back is not None and back[1] in labels,'missing dedicated backedge')
            header=back[1];h=labels[header]
            require(start+4<h<index-1,'header is not earlier in same procedure')
            compare=re.fullmatch(r'lt '+induction+r' (v\d+) -> ([A-Za-z_][A-Za-z_0-9]*) ([A-Za-z_][A-Za-z_0-9]*)',text[h+1])
            require(compare is not None,'header does not compare the same index to captured bound')
            bound,body,done=compare.groups()
            require(bound!=induction and body in labels and done in labels,'aliased homes or missing targets')
            require(labels[body]==h+2 and labels[done]==index+3 and text[index-1].endswith(':'),'unsupported dedicated body/latch/done shape')
            latch=text[index-1][:-1];require(labels.get(latch)==index-1,'missing unique latch')
            require(text[h-1]=='jump '+header and text[h-2]=='set '+induction+' 0','missing zero initialization/header entry')
            require(text[h-3]==f'le {bound} {maximum} else {trap}','captured-bound guard differs')
            require(re.fullmatch(r'set '+bound+r' (?:v\d+|[0-9]+)',text[h-4]) is not None,'missing fresh bound capture')
            require(all(at(i,position) for i in (h-4,h-3,h+1,index,index+1)),'guard/add/header/capture SourceFor mapping differs')
            require(at(h-2,positions[position]),'index initialization does not map to this For index token')
            require(all(unmapped(i) for i in (h-1,h,h+2,index-1,index+2,index+3)),'control-only scaffolding unexpectedly mapped')
            header_refs=[i for i in range(start+1,end) if re.search(r'\b'+re.escape(header)+r'\b',text[i]) and i!=h]
            same(header_refs,[h-1,index+2],'header has unknown additional route')
            sites.append(dict(procedure=name,guard_line=index+2,add_line=index+1,header_line=h+1,
                index=induction,bound=bound,maximum=maximum,latch=latch,header=header,body=body,done=done,
                source_line=position[0],source_column=position[1]))
    require(sites,'no supported mapped unit-For latch')
    same(sorted(mapped_adds),sorted(s['add_line']-1 for s in sites),'unknown SourceFor-mapped add/stride')
    return sorted(sites,key=lambda site:site['guard_line'])

def compare_artifacts(baseline_core,baseline_map,candidate_core,candidate_map,source):
    sites=classify(baseline_core,baseline_map,source)
    deleted={site['guard_line'] for site in sites}
    baseline_lines=baseline_core.splitlines(keepends=True)
    expected=''.join(line for number,line in enumerate(baseline_lines,1) if number not in deleted)
    require(candidate_core==expected,'candidate changed Core bytes outside the classified latch-guard deletion set')
    expected_map=deepcopy(baseline_map);new=[]
    for row in baseline_map['mappings']:
        old=row['core_line']
        if old in deleted:continue
        row=deepcopy(row);row['core_line']=old-sum(line<old for line in deleted);new.append(row)
    expected_map['mappings']=new
    mapping(candidate_map,candidate_core.splitlines(keepends=True))
    same(candidate_map,expected_map,'candidate actual Source map is stale or differs beyond deleted-line renumbering')
    return dict(status='matches-exact-for-latch-artifact-restriction',removed_guard_lines=sorted(deleted),
        removed_count=len(deleted),sites=sites,scope='Artifact restriction only; no general dominance/call-write/range/custody/native proof; optimizer is not implemented here.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('source','before-core','before-map','after-core','after-map'):p.add_argument('--'+name,type=Path,required=True)
    args=p.parse_args();read=lambda name:getattr(args,name).read_text()
    print(json.dumps(compare_artifacts(read('before_core'),decode(read('before_map')),read('after_core'),decode(read('after_map')),read('source')),indent=2))
    return 0

if __name__=='__main__':raise SystemExit(main())
