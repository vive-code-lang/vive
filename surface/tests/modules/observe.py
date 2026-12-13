"""Run a scalar module export inside a frozen C observer."""
import json
import os
from pathlib import Path
import subprocess

from core.tests.integration.reference_cases import native_rows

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
