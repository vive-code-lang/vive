"""Measure the original LOCO send/receive region and retain exclusive function and branch costs."""
from collections import Counter, defaultdict
from pathlib import Path
import collections
import json
import re
import subprocess
import sys

def counts(text):
    # Callgrind's function self costs and call edges are separate. Ignore
    # the latter when attributing the actual guest instructions to bodies.
    names={}
    costs=collections.Counter()
    function=''
    edge=False
    for line in text.splitlines():
        if line.startswith('fn='):
            field=line[3:]
            parsed=re.match(r'\((\d+)\)(?: (.*))?$',field)
            if parsed:
                index,definition=parsed.groups()
                if definition:names[index]=definition
                function=names.get(index,'#'+index)
            else:
                function=field
            edge=False
        elif line.startswith('cfn='):
            field=line[4:]
            parsed=re.match(r'\((\d+)\) (.+)$',field)
            if parsed:names[parsed[1]]=parsed[2]
        elif line.startswith('calls='):
            edge=True
        elif re.match(r'^(?:[+-]?\d+|\*)\s+\d+',line):
            if not edge:
                costs[function]+=int(line.split()[1])
            edge=False
    total=int(re.search(r'^totals: (\d+)',text,re.M)[1])
    assert sum(costs.values())==total,(sum(costs.values()),total)
    return total,dict(costs.most_common())


def branches(profile):
    names={}
    counts=defaultdict(Counter)
    addresses=defaultdict(lambda:defaultdict(Counter))
    positions=next(line.split()[1:] for line in profile.splitlines() if line.startswith('positions:'))
    assert positions==['instr','line'],positions
    events=next(line.split()[1:] for line in profile.splitlines() if line.startswith('events:'))
    assert events==['Ir','Bc','Bcm','Bi','Bim'],events
    function=''
    edge=False
    for line in profile.splitlines():
        field=re.match(r'(c?fn)=\((\d+)\)(?: (.+))?$',line)
        if field:
            kind,index,name=field.groups()
            if name:names[index]=name
            if kind=='fn':
                function=index
                edge=False
        elif line.startswith('calls='):
            edge=True
        elif re.match(r'^(?:0x[0-9a-fA-F]+|\d+)\s+',line):
            if not edge:
                words=line.split()
                value=dict(zip(events,map(int,words[len(positions):])))
                counts[function].update(value)
                addresses[function][words[0]].update(value)
            edge=False
    totals=dict(zip(events,map(int,next(line for line in profile.splitlines() if line.startswith('totals:')).split()[1:]),strict=True))
    bodies=defaultdict(Counter)
    locus=defaultdict(lambda:defaultdict(Counter))
    for index,body in counts.items():bodies[names.get(index,index)].update(body)
    for index,rows in addresses.items():
        name=names.get(index,index)
        if 'loco' in name.lower() or 'vv_p_' in name:
            for address,values in rows.items():locus[name][address].update(values)
    assert {e:sum(body[e] for body in bodies.values()) for e in events}==totals
    by_address={name:dict(sorted(rows.items(),key=lambda row:-row[1]['Bcm'])) for name,rows in locus.items()}
    return totals,dict(sorted(bodies.items(),key=lambda field:-field[1]['Ir'])),by_address


mode,trace_file,receipt_file,*command = sys.argv[1:]
trace = Path(trace_file)
flags = ['--cache-sim=no','--branch-sim='+('yes' if mode=='branches' else 'no'),'--collect-atstart=no']
if mode=='branches':
    flags += ['--dump-instr=yes','--compress-pos=no']
result = subprocess.run(['valgrind','--tool=callgrind',*flags,'--toggle-collect=avcodec_send_packet',
                         '--toggle-collect=avcodec_receive_frame','--callgrind-out-file='+str(trace),*command],
                        stdout=subprocess.PIPE,check=True)
registered = json.loads(result.stdout)
if registered['repeat']!=1 or registered['frames']!=registered['packets'] or registered['elapsed_ns']!=0:
    raise ValueError('the marked LOCO resident did not verify one complete original film')
profile = trace.read_text()
if mode=='branches':
    totals,bodies,addresses = branches(profile)
else:
    ir,bodies = counts(profile)
    totals,addresses = {'Ir':ir},{}
Path(receipt_file).write_text(json.dumps(dict(totals=totals,bodies=bodies,addresses=addresses,registered=registered))+'\n')
print(json.dumps(dict(totals,registered_frames=registered['frames'],decoded_bytes=registered['bytes'])))
