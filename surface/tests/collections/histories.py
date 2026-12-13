"""Compare a collection entry against its Reference and native allocation histories."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from core.tests.integration.reference_cases import Call, check_calls
from core.tests.integration.scalar_cases import CORE


def check_histories(source, entry, packet):
    data = json.loads((packet / 'CASES.json').read_text())
    cases = data['cases']
    calls = [Call(entry, tuple(c['inputs']), c['reference_expected']['words'],
                  attempts=c['reference_expected']['allocation_attempts'], deny=c['deny_allocation'])
             for c in cases]
    check_calls(source, calls, CORE)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        code = subprocess.check_output([CORE / '.lake/build/bin/nativeC', 'export',
                                        source, entry, data['native_symbol']])
        (work / 'unit.c').write_bytes(code)
        binary = work / 'observe'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', CORE / 'runtime',
                        '-I', work, CORE.parent / data['observer'], '-o', binary], check=True)
        records = [' '.join(map(str, [*c['inputs'], c['deny_allocation']])) for c in cases]
        rows = subprocess.check_output([binary], text=True, input='\n'.join(records) + '\n')
    for case, row in zip(cases, rows.splitlines(), strict=True):
        assert json.loads(row) == case['expected'], (case['id'], row, case['expected'])
