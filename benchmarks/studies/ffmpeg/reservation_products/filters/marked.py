#!/usr/bin/env python3
"""Read guest instructions from the original Callgrind region or whole process."""
import argparse
import json
import re
from pathlib import Path
import subprocess
import tempfile


def function_counts(lines, symbols):
    names, calls, own, children = {}, {}, {}, {}
    current = callee = edge = None
    positions = 1
    for line in lines:
        if line.startswith('positions:'):
            positions = len(line.split())-1
        elif line.startswith(('fn=', 'cfn=')):
            value = line.split('=',1)[1]
            match = re.fullmatch(r'\((\d+)\)(?: (.*))?',value)
            if match:
                value, label = match.groups()
                if label:
                    names[value] = label
            if line.startswith('fn='):
                current = value
            else:
                callee = value
        elif line.startswith('calls='):
            calls[callee] = calls.get(callee,0)+int(line.split()[0][6:])
            edge = current
        elif current is not None and line and line[0] in '*+-0123456789':
            fields = line.split()
            if len(fields)>positions:
                costs = children if edge is not None else own
                costs[current] = costs.get(current,0)+int(fields[positions])
            edge = None
    def total(values, symbol):
        return sum(value for key,value in values.items() if names.get(key,key)==symbol)
    return {symbol:{'calls':total(calls,symbol),'self':total(own,symbol),
                    'inclusive':total(own,symbol)+total(children,symbol)} for symbol in symbols}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('scope',help='request, whole, or function=NAME')
    parser.add_argument('argv',nargs=argparse.REMAINDER)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-filter-profile-') as name:
        root = Path(name)
        stem = root/'callgrind.out'
        cmd = ['valgrind','--tool=callgrind','--quiet','--callgrind-out-file='+str(stem)]
        if args.scope in ('request','instrument'):
            cmd.append('--instr-atstart=no')
        elif args.scope == 'toggles':
            cmd.append('--collect-atstart=no')
        elif args.scope.startswith('function='):
            cmd += ['--collect-atstart=no','--toggle-collect='+args.scope.split('=',1)[1]]
        subprocess.run([*cmd,*args.argv],stdout=subprocess.PIPE,check=True)
        profiles = []
        functions = {}
        for path in root.glob('callgrind.out*'):
            text = path.read_text()
            if args.scope == 'request' and 'desc: Trigger: Client Request' not in text:
                continue
            events = next(line.split()[1:] for line in text.splitlines() if line.startswith('events:'))
            totals = next(line.split()[1:] for line in text.splitlines() if line.startswith('totals:'))
            profiles.append(int(totals[events.index('Ir')]))
            if args.scope.startswith('whole='):
                functions = function_counts(text.splitlines(),args.scope[6:].split(','))
        if len(profiles)!=1 or profiles[0]<=0:
            raise ValueError(f'expected one nonempty {args.scope} instruction profile, got {profiles}')
        result = {'guest_instructions':profiles[0],'region':args.scope}
        if functions:
            result['functions'] = functions
        print(json.dumps(result))


if __name__ == '__main__':
    main()
