# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Count guest instructions in the region marked by the original registered C client."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if __name__ == '__main__':
    initial, *command = sys.argv[1:]
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        profile, log = root / 'callgrind', root / 'log'
        instrument = '--instr-atstart=no' if initial == 'start' else '--collect-atstart=no'
        completed = subprocess.run(['valgrind','--tool=callgrind',instrument,'--cache-sim=no','--branch-sim=no',
            '--log-file=' + str(log),'--callgrind-out-file=' + str(profile),*command],capture_output=True,check=True)
        trace = profile.read_text().splitlines()
        names = next(row.split()[1:] for row in trace if row.startswith('events:'))
        counts = next(map(int,row.split()[1:]) for row in trace if row.startswith('totals:'))
        retired = dict(zip(names,counts))['Ir']
        observed = re.search(r'Collected\s*:\s*([\d,]+)',log.read_text())
        if not observed or retired != int(observed[1].replace(',', '')) or retired <= 0:
            raise ValueError('Callgrind totals and collected event count differ')
        print(json.dumps(dict(guest_instructions=retired, stdout_bytes=len(completed.stdout),
                              stdout_sha256=hashlib.sha256(completed.stdout).hexdigest())))
