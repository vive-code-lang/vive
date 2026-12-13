"""Run word-only observation entries against literal outcomes and untouched outputs."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from core.tests.integration.reference_cases import Call, check_calls
from core.tests.integration.scalar_cases import CORE
from surface.tests.propagation.transport import caller


def check_outcomes(source, entry, width, cases, flags=('-O2',)):
    expected = [dict(inputs=c['inputs'], ok=c['expected']['status'] == 'returned',
                     words=c['expected'].get('words', []), fault=None) for c in cases]
    calls = [Call(entry, tuple(c['inputs']),
                  (c['words'][0] if width == 1 else c['words']) if c['ok'] else None)
             for c in expected]
    check_calls(source, calls, CORE)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        worker, main, executable = work / 'worker.c', work / 'caller.c', work / 'run'
        worker.write_bytes(subprocess.check_output([
            CORE / '.lake/build/bin/nativeC', 'export', source, entry, 'vive_outcome']))
        main.write_text(caller(len(cases[0]['inputs']), width))
        subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', *flags,
                        '-I', CORE / 'runtime', worker, main, '-o', executable], check=True)
        args = [','.join(map(str, c['inputs'])) for c in cases]
        actual = subprocess.check_output([executable, *args])
    for row, want in zip(actual.splitlines(), expected, strict=True):
        assert json.loads(row) == want, (entry, row, want)
