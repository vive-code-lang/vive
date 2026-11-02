"""Prepare a pinned Core exporter for Surface artifact measurements."""
import subprocess
import sys

from benchmarks.build import lake_for
from benchmarks.studies.core.footprints.objects import issuer_source


def core_exporter(args, issuer, study, root):
    if args.issuer_core:
        core = args.issuer_core.resolve()
        return core, [core/'.lake/build/bin/nativeC']
    core = issuer_source(study, issuer, args.cache.resolve(), root)
    native = core/'.lake/build/bin/nativeC'
    if native.is_file():
        return core, [native]
    # Interpreting the historical main needs its Lean modules, without a full native link.
    lake = lake_for(root/'core', args.lake)
    imports = [line.split()[1] for line in (core/'NativeMain.lean').read_text().splitlines()
               if line.startswith('import ')]
    subprocess.run([lake, 'build', *imports], cwd=core, check=True, stdout=sys.stderr)
    return core, [lake, 'env', 'lean', '--run', 'NativeMain.lean']
