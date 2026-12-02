# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise the composed source and ownership proofs on whole application graphs."""
import json
from pathlib import Path
import subprocess
import tomllib

CORE = Path(__file__).resolve().parents[3]
LSP = CORE / '.lake/build/bin/viveLsp'
EXAMPLES = CORE.parent / 'examples'


def check(directory):
    packet = subprocess.check_output([LSP, '--coverage', directory, '--entries'])
    rows = json.loads(packet)['exports']
    names = {row['sourceName'] for row in rows} | {row['procedure'] for row in rows}
    programs = tomllib.loads((directory / 'vive.toml').read_text()).get('bin', {})
    missing = set(programs.values()) - names
    if not rows or missing:
        raise AssertionError(f"{directory.name} has no bodies or is missing binaries {missing}")
    hosted = 0
    for row in rows:
        claims = row['proofs']

        def require(name, allowed):
            result = claims.get(name, {})
            if result.get('status') not in allowed:
                raise AssertionError((directory.name, row['sourceName'], name, result.get('firstUnsupported')))

        for key in ('typing', 'sourceContract', 'sourceEvaluation', 'selectedLink', 'sourceProgram'):
            require(key, ('proved',))
        workers = claims['sourceProgram']['workers']
        if workers['providers']:
            hosted += 1
            for key in ('hostedFrame', 'hostedExecution', 'providerABI', 'sourceSafety', 'sourceOwnership'):
                require(key, ('conditional',))
        else:
            for key in ('referenceFrame', 'sourceSafety', 'sourceOwnership'):
                require(key, ('proved',))
        expected = ('conditional',) if workers['providers'] else ('proved',)
        for key in ('nativeTransfers', 'nativeBounds', 'byteAuthority'):
            require(key, expected)
        if 'interleaving' in claims:
            require('scheduledBounds', expected)
            require('workerSeparation', expected)
    print(f'{directory.name} — {len(rows)} source and link proofs, '
          f'{len(rows) - hosted} closed and {hosted} provider-dependent ownership proofs')


def main():
    for manifest in sorted((EXAMPLES / 'durable-kv').glob('*/vive.toml')):
        check(manifest.parent)
    check(EXAMPLES / 'benchmarks-game')


if __name__ == '__main__':
    main()

