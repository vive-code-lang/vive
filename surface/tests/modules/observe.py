"""Run a scalar module export inside a frozen C observer."""
import json
import os
from pathlib import Path
import subprocess

from core.tests.integration.reference_cases import Call, check_calls, native_rows

CORE = Path(__file__).resolve().parents[3] / 'core'


def check_export(work, entry, symbol, observer, rows):
    unit = subprocess.check_output([CORE / '.lake/build/bin/nativeC', 'export',
                                    work / 'source.vive', entry, symbol])
    (work / 'unit.c').write_bytes(unit)
    for opt in ('-O0', '-O2'):
        binary = work / 'observer'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', opt, '-I', CORE / 'runtime',
                        '-I', work, observer, '-o', binary], check=True)
        answers = native_rows(binary, (args for args, _ in rows))
        for (args, expected), line in zip(rows, answers, strict=True):
            actual = json.loads(line)
            assert actual == expected, (entry, opt, args, actual, expected)


def check_vector(work, observer, rows):
    """Observe vector release and keep the original allocator trace and sentinels."""
    calls = []
    for row in rows:
        ref = row['reference']
        result = ref['words'] if ref['status'] == 'returned' else None
        calls.append(Call('observe', tuple(row['inputs']), result,
                          deny=row['deny_allocation'], attempts=ref['allocation_attempts']))
    check_calls(work / 'source.vive', calls, CORE)
    check_export(work, 'observe', 'vive_vector', observer,
                 [([*r['inputs'], r['deny_allocation']], r['native']) for r in rows])
