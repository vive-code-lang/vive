"""Count the original marked call and independently grade the complete first-frame output."""
from collections import Counter
import json
import re
from pathlib import Path
import subprocess
import sys

def call_counts(lines):
    labels,counts = {},Counter()
    target = ''
    for line in lines:
        if line.startswith(('fn=','cfn=')):
            value = line.split('=',1)[1]
            name = re.match(r'^\((\d+)\)(?: (.*))?$',value)
            if name:
                number,definition = name.groups()
                if definition:
                    labels[number] = definition
                value = labels.get(number,'')
            if line.startswith('cfn='):
                target = value
        elif line.startswith('calls=') and target:
            counts[target] += int(line.split('=',1)[1].split()[0])
            target = ''
    return counts


symbol,arm,expected,saved,trace,*command = sys.argv[1:]
process = subprocess.run(['valgrind','--tool=callgrind','--collect-atstart=no','--dump-instr=yes',
                         '--toggle-collect='+symbol,'--callgrind-out-file='+trace,*command],capture_output=True,check=True)
if process.stdout!=Path(expected).read_bytes():
    raise ValueError('the marked decoder changed the independently reconstructed first frame')
Path(saved).write_bytes(process.stdout)
lines = Path(trace).read_text().splitlines()
events = next(line.split()[1:] for line in lines if line.startswith('events:'))
totals = next(line.split()[1:] for line in lines if line.startswith('summary:'))
instructions = int(totals[events.index('Ir')])
linked = any(line.split()[-1]==symbol for line in subprocess.check_output(['nm','--defined-only',command[0]],text=True).splitlines() if line.split())
expected_link = symbol!='vive_cyuv_row' or arm!='release-stock'
if linked!=expected_link or bool(instructions)!=expected_link:
    raise ValueError(f'{arm} {symbol} has an unexpected linked or executed marker')
calls = call_counts(lines)
print(json.dumps(dict(callback_ir=instructions,marked_symbol=symbol,linked_marker=linked,
                      decoder_calls=calls['cyuv_decode_frame'],external_row_calls=calls['vive_cyuv_row'],
                      complete_frame_bytes=len(process.stdout))))
