"""Collect an original registered symbol and its instruction-addressed row branch counters."""
import json
from pathlib import Path
import subprocess
import sys

from guard_counts import classify


def main():
    symbol,arm,sites_file,expected,saved,trace,program,passes,packets = sys.argv[1:]
    child = subprocess.run(['valgrind','--tool=callgrind','--branch-sim=yes','--cache-sim=no','--collect-atstart=no',
                            '--dump-instr=yes','--collect-jumps=yes','--toggle-collect='+symbol,'--callgrind-out-file='+trace,
                            program,passes,packets],capture_output=True,check=True)
    if child.stdout!=Path(expected).read_bytes():
        raise ValueError('the marked native resident changed the complete independently reconstructed film')
    Path(saved).write_bytes(child.stdout)
    lines = Path(trace).read_text().splitlines()
    events = next(line.split()[1:] for line in lines if line.startswith('events:'))
    totals = next(line.split()[1:] for line in lines if line.startswith('summary:'))
    data = dict(zip(events,map(int,totals)))
    report = dict(marked_symbol=symbol,callback_ir=data.get('Ir',0),conditional_branches=data.get('Bc',0),
                  conditional_misses=data.get('Bcm',0),indirect_branches=data.get('Bi',0),indirect_misses=data.get('Bim',0),
                  complete_output_bytes=len(child.stdout),registered_frames=128*int(passes))
    if sites_file!='-':
        measured = classify(Path(trace),Path(program))
        report['pc_counters'] = [{'offset':v['row_offset'],'condition':v['mnemonic'],'previous':v['previous'],
                                  'retirements':v['retirements'],'branches':v['branches'],
                                  'simulated_misses':v['simulated_misses']} for v in measured['hot_checks']]
        report['hot_check_branches'] = measured['hot_check_branches']
        report['hot_check_misses'] = measured['hot_check_misses']
    print(json.dumps(report,separators=(',',':')))


if __name__=='__main__':
    main()
