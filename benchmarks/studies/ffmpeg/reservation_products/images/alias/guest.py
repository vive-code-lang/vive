"""Collect guest instructions strictly inside the registered Alias PIX callback."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile


def main():
    symbol,expected,*argv = sys.argv[1:]
    with tempfile.TemporaryDirectory() as directory:
        trace = Path(directory)/'callback.cg'
        result = subprocess.run(['valgrind','--tool=callgrind','--collect-atstart=no','--toggle-collect='+symbol,
                                 '--callgrind-out-file='+str(trace),*argv],capture_output=True,check=True)
        if b'receive=0 ' not in result.stdout or Path(argv[3]).read_bytes()!=Path(expected).read_bytes():
            raise ValueError('registered callback changed its status or complete active output')
        events = next(line for line in trace.read_text().splitlines() if line.startswith('totals:'))
        ir = int(events.split()[1])
        if ir<=0:
            raise ValueError('Callgrind did not enter the registered callback')
        print(json.dumps({'callback_ir':ir,'output_bytes':Path(expected).stat().st_size}))


if __name__ == '__main__':
    main()
