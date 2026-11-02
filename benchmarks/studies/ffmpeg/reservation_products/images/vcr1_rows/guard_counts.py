"""Original R38 linked vv_p_0 branch and early-return observer."""
from pathlib import Path
import re
import subprocess


def costs(tape):
    address=0
    active=False
    names={}
    costs={}
    for line in tape.read_text().splitlines():
        if line.startswith(('fn=', 'cfn=')):
            encoded=line.split('=', 1)[1]
            match=re.fullmatch(r'\((\d+)\)(?: (.*))?', encoded)
            if match:
                number, definition=match.groups()
                if definition:
                    names[number]=definition
                encoded=names.get(number, '')
            if line.startswith('fn='):
                active=encoded=='vv_p_0'
            continue
        if not active or not line or not (line[0].isdigit() or line[0] in '+-*'):
            continue
        fields=line.split()
        pos=fields[0]
        if pos.startswith('0x'):
            address=int(pos,16)
        elif pos!='*':
            address+=int(pos)
        if len(fields)>2:
            nums=list(map(int,fields[2:]))
            costs[address]=[s+n for s,n in zip(costs.get(address,[0]*5),nums+[0]*(5-len(nums)),strict=True)]
    return costs


def disassemble(exe,first,last):
    text=subprocess.check_output(['objdump','-d','--no-show-raw-insn',f'--start-address={first}',f'--stop-address={last+16}',exe],text=True)
    instructions={}
    for line in text.splitlines():
        match=re.match(r'^\s*([0-9a-f]+):\s+(\S+)\s*(.*)',line)
        if match:
            instructions[int(match[1],16)]=(match[2],match[3])
    return instructions


def early_returns(instructions):
    items=list(instructions.items())
    exits=set()
    for n,(addr,(op,arg)) in enumerate(items):
        if op!='xor' or arg!='%eax,%eax':
            continue
        tail=[row[1][0] for row in items[n+1:n+12]]
        if 'ret' in tail and all(x=='pop' for x in tail[:tail.index('ret')]):
            exits.add(addr)
            if tail.index('ret'):
                exits.add(items[n+1][0])
    return exits


def classify(tape,exe=None):
    lines=tape.read_text().splitlines()
    if exe is None:
        exe=Path(next(line.split()[1] for line in lines if line.startswith('cmd:')))
    counters=costs(tape)
    code=disassemble(exe,min(counters),max(counters))
    exits=early_returns(code)
    instructions=list(code)
    hot=[]
    for i,(addr,(op,arg)) in enumerate(code.items()):
        if not op.startswith('j') or op=='jmp' or addr not in counters:
            continue
        target=re.match(r'^([0-9a-f]+) ',arg)
        if not target or int(target[1],16) not in exits or counters[addr][1]<=18432:
            continue
        previous=instructions[i-1]
        hot.append({'image_addr':hex(addr),'row_offset':addr-min(counters),'mnemonic':op,'target':target[1],
                    'previous':' '.join(code[previous]),'retirements':counters[addr][0],'branches':counters[addr][1],
                    'simulated_misses':counters[addr][2]})
    assert exits and hot and all(item['retirements']==item['branches'] for item in hot)
    return {'program':str(exe),'row_start':hex(min(counters)),'row_return_zero':[hex(j) for j in sorted(exits)],'hot_checks':hot,
            'hot_check_branches':sum(h['branches'] for h in hot),'hot_check_misses':sum(h['simulated_misses'] for h in hot)}
