"""Build the prerequisites of the selected Core checks together, then run their independent clients."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from fnmatch import fnmatchcase
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
INTEGRATION = CORE / 'tests/integration'
UNITS = CORE / 'tests/unit'

sys.path.insert(0, str(ROOT))
from scripts.lean_tools import module_name


@dataclass(frozen=True)
class Check:
    path: Path
    targets: tuple[str, ...]
    command: tuple[str | Path, ...] = ()
    cwd: Path = ROOT
    replays: tuple[Path, ...] = ()

    @property
    def files(self):
        return (self.path, *self.replays)


def unit(name):
    return Check(UNITS / (name + '.lean'), ('+unit.' + name,))


def imports(path):
    return f'+{module_name((INTEGRATION / path).relative_to(CORE))}:deps'


def lean(path, *args, run=True):
    path = INTEGRATION / path
    entry = ('--run',) if run else ()
    command = ('lake', 'env', 'lean', *entry, path.relative_to(CORE), *args)
    return Check(path, (imports(path),), command, CORE)


def compiled(path, target, *args, replays=()):
    return Check(INTEGRATION / path, (target,), (CORE / '.lake/build/bin' / target, *args), CORE, replays)


def python(path, *targets, args=(), replay=()):
    path = INTEGRATION / path
    replays = (replay,) if isinstance(replay, Path) else replay
    return Check(path, targets, (sys.executable, path, *args), replays=replays)


def package_clients(script, pattern, **tools):
    replay = INTEGRATION / 'packages' / script
    return [python(p, 'packageCore', *tools.get(p.stem, ()), replay=replay)
            for p in sorted(replay.parent.glob(pattern))]


def object_clients(directory, *execution_tools):
    root = INTEGRATION / directory
    replay = root / 'check.py'
    return [
        python(root / 'admission.py', 'vive', replay=replay),
        python(root / 'execution.py', 'nativeC', REFERENCE_CASES, *execution_tools, replay=replay),
        python(root / 'proofs.py', 'vive', 'viveCoverage', replay=replay),
    ]


def framed_clients():
    replay = INTEGRATION / 'source_forms/frame_places.py'
    root = replay.with_suffix('')
    tools = ('vive', 'nativeC', REFERENCE_CASES)
    return [
        python(root / 'declarations.py', *tools, 'declarations', replay=replay),
        python(root / 'ownership.py', *tools, replay=replay),
        python(root / 'exports.py', *tools, 'surfaceCompiler', replay=replay),
        python(root / 'inputs.py', *tools, 'viveCoverage', replay=replay),
        python(root / 'transfers.py', *tools, 'viveCoverage', replay=replay),
        python(root / 'package.py', 'packageCore', replay=replay),
    ]


def logical_clients():
    replay = INTEGRATION / 'source_forms/logical_calls.py'
    for script in sorted(replay.with_suffix('').glob('*.py')):
        if script.stem == 'caller':
            continue
        targets = ['nativeC']
        if not script.stem.startswith('native_'):
            targets.extend(('vive', 'viveCoverage'))
        if script.stem == 'declarations':
            targets.append('surfaceCompiler')
        yield python(script, *targets, replay=replay)


def compiled_clients(target, driver):
    def client(path, *args):
        return compiled(path, target, *args, replays=(INTEGRATION / driver,))
    return client


loop_plan = compiled_clients('loopPlans', 'loop_plans/Replay.lean')
program_test = compiled_clients('surfacePrograms', 'tooling/ProgramTests.lean')
bounds_test = compiled_clients('optimizerBounds', 'checked_optimizer/BoundsTests.lean')


def lane_clients():
    base = INTEGRATION / 'typed_lanes'
    tools = ('nativeC', REFERENCE_CASES)
    for name in ('words', 'sobel'):
        yield python(base / f'{name}.py', *tools, replay=base / 'check.py')
    for path in sorted(base.glob('map_*.py')):
        yield python(path, *tools, replay=(base / 'check.py', base / 'maps.py'))


NETWORK = CORE / 'bench/concurrency/network-effects'
NETWORK_CHECK = python(NETWORK / 'replay.py', 'vive', 'viveCoverage',
                       imports(NETWORK / 'Cases.lean'), args=('--proof-only',))
LINKED_CALLS = [
    python('linked_calls/admission.py', 'vive', 'declarations', replay=INTEGRATION / 'linked_calls.py'),
    *(python(f'linked_calls/{name}.py', 'vive', 'nativeC', replay=INTEGRATION / 'linked_calls.py')
      for name in ('banks', 'exports', 'services')),
]
CORRESPONDENCE = [
    unit('CoreTyping'), unit('ReferenceOwnership'),
    program_test('tooling/SurfacePrograms.lean'),
    program_test('tooling/Correspondence.lean', 'correspondence'),
    program_test('tooling/Linking.lean', 'linking'),
    program_test('tooling/NativeTransfers.lean', 'transfers'),
]
REFERENCE_CASES = 'referenceCases'
IEEE = INTEGRATION / 'ieee_bits/check.py'
INTEGERS = INTEGRATION / 'integers/check.py'
CALLBACK_OWNERSHIP = compiled('foreign_callback/Ownership.lean', 'callbackOwnership')
ELISION = bounds_test('checked_optimizer/Elision.lean', 'elision')
DECISIONS = bounds_test('checked_optimizer/Decisions.lean', 'decisions',
                        'tests/integration/checked_optimizer/accesses.vive')

# Unit checks run during the build. Each client declares its executables and
# Lean entry points so a focused run uses the same prerequisites as a suite.
SUITES = {
    'core-build-inputs': [
        python(UNITS / 'native_object_inputs_check.py'),
        python('native_artifacts_check.py', 'nativeC'),
        python('embedded_sources.py'),
    ],
    'core-formal': [
        python(ROOT / 'scripts/check_lean.py', 'Vive', args=('--with-core',)),
        unit('SurfaceLexer'), *CORRESPONDENCE,
        lean(CORE / 'bench/declarations/Visibility.lean', run=False),
        lean(CORE / 'examples/check-service.lean', run=False),
        lean(CORE / 'examples/check-interleaving.lean', run=False),
        lean(CORE / 'std/tests/sync/Arena.lean'),
        python('tooling/programs.py', 'viveCoverage'),
        compiled('integers/Rendered.lean', 'renderedIntegers'), CALLBACK_OWNERSHIP,
        ELISION, NETWORK_CHECK,
    ],
    'core-packages': [
        *package_clients('check.py', 'native_*.py', native_applications=('surfaceCompiler', 'vive')),
        *package_clients('edit_plans.py', 'plan_*.py'),
        *package_clients('scoped_imports.py', 'import_*.py', import_templates=('vive', 'viveCoverage')),
        python('packages/returned_indices.py', 'packageCore'),
        *package_clients('mixed_check.py', 'interop_*.py'),
        python('packages/framed_files.py', 'nativeC', 'surfaceCompiler', 'vive',
               replay=INTEGRATION / 'packages/mixed_check.py'),
        *package_clients('mixed_oracle.py', 'oracle_*.py'),
        python(ROOT / 'surface/tests/package-interop/task-projection/check.py', 'packageCore'),
        lean('packages/Effects.lean'),
        lean('packages/BindingFamilies.lean'),
    ],
    'core-differential': [
        *LINKED_CALLS, python('differential/check.py', 'nativeC', REFERENCE_CASES),
        python('portable_sha/check.py', 'nativeC', REFERENCE_CASES),
        *(python(CORE / 'bench/foreign' / view / 'check.py', 'nativeC', args=('--cc', os.getenv('CC', 'clang')))
          for view in ('readonly-view', 'writable-view')),
    ],
    'core-tooling': [
        *CORRESPONDENCE,
        python('tooling/inspection.py', 'vive', 'viveCoverage'),
        python('tooling/edits.py', 'viveEdit', 'viveCoverage'),
        python('tooling/holes.py', 'viveLsp', 'vive', 'nativeC'),
        python('tooling/debug.py', 'nativeC', 'surfaceCompiler'),
        python('tooling/package_debug.py', 'packageCore'),
        python('tooling/lsp.py', 'viveLsp'), python('tooling/project_lsp.py', 'viveLsp', 'packageCore'),
    ],
    'core-word-unit': [unit('WordSSA')],
    'core-byte-unit': [unit('Difference')],
    'core-loop-unit': [unit(p.stem) for p in sorted(UNITS.glob('Loop*.lean'))],
    'core-byte-integration': [
        DECISIONS, python('fixed_byte_reads.py', 'nativeC', REFERENCE_CASES),
        python('named_byte_fields.py', 'nativeC', 'declarations', imports('named_byte_fields.lean')),
        ELISION,
    ],
    'core-optimizer': [
        DECISIONS,
        python('optimizer_tools.py', 'vive', 'nativeC', 'surfaceCompiler'),
        python('optimizer_replay.py', 'vive', replay=INTEGRATION / 'optimizer_tools.py'),
    ],
    'core-source-forms': [
        unit('SurfaceLexer'),
        python('typed_modules/check.py', 'vive', 'nativeC', 'surfaceCompiler', 'packageCore'),
        python('typed_modules/packages.py', 'vive', 'packageCore'),
        python('callable/check.py', 'vive', 'nativeC', REFERENCE_CASES),
        python('callable/packages.py', 'packageCore'),
        python('integers/admission.py', 'vive', replay=INTEGERS),
        python('integers/scalars.py', 'nativeC', REFERENCE_CASES, replay=INTEGERS),
        python('integers/storage.py', 'nativeC', replay=INTEGERS),
        python('integers/proofs.py', 'vive', 'viveCoverage', replay=INTEGERS),
        *object_clients('objects'),
        *object_clients('object_views', 'vive'),
        python('object_providers/check.py', 'vive', 'nativeC'),
        python('foreign_callback/check.py', 'vive', 'nativeC', 'packageCore'),
        python('open_interface/check.py', 'vive', 'nativeC', 'packageCore'),
        python('allocators/check.py', 'vive', 'nativeC', 'packageCore'),
        python('compatibility/1.0/check.py', 'nativeC', REFERENCE_CASES),
        python('source_forms/check.py', 'vive', 'surfaceCompiler'),
        *framed_clients(),
        *logical_clients(),
        python('source_forms/hex.py', 'vive'),
        python('source_forms/propagate.py', 'vive', 'nativeC'), python('source_forms/word_or.py', 'vive', 'nativeC'),
    ],
    'core-host-integration': [
        unit('HostTransport'), unit('OutputPlacement'), CALLBACK_OWNERSHIP,
        python('host_views.py', 'vive', 'nativeC', imports('checked_optimizer/HostViews.lean')),
        python('host_storage/check.py', 'nativeC'), python('host_text/check.py', 'nativeC'),
        python('scan_views.py', 'nativeC'), python('initialization/check.py', 'nativeC'),
    ],
    'core-linked-calls': [
        lean(CORE / 'std/tests/sync/Projection.lean'), NETWORK_CHECK, *LINKED_CALLS,
        python('requirements/check.py', 'vive', 'nativeC', 'declarations'),
        *object_clients('place_values'),
        *(python(CORE / f'std/tests/sync/{name}.py', tool, replay=CORE / 'std/tests/sync/check.py')
          for name, tool in [('ownership', 'vive'), ('policies', 'vive'), ('workers', 'nativeC')]),
    ],
    'core-loop-integration': [
        loop_plan('checked_optimizer/OrderedMaps.lean', 'maps', 'tests/fixtures/media/pcm.vive'),
        lean('ordered_loops/Guards.lean'),
        loop_plan('loop_plans/Reference.lean', 'reference', '../benchmarks/studies/core/checked_lanes/fixtures/byte/multiview.vive'),
        loop_plan('loop_plans/AffineExits.lean', 'exits'),
        loop_plan('loop_plans/CallAccess.lean', 'calls'),
        loop_plan('loop_storage.lean', 'storage'),
        loop_plan('loop_affine/Plans.lean', 'affine', 'tests/integration/loop_affine/kernels.vive'),
        python('loop_affine/check.py', 'nativeC', REFERENCE_CASES),
        python('loop_affine/rank.py', 'vive', 'nativeC', REFERENCE_CASES),
        python('loop_qualification/refusing_nest.py', 'nativeC', REFERENCE_CASES),
        python('loop_qualification/linear_fold.py', 'vive', 'nativeC', REFERENCE_CASES),
        python('loop_qualification/packed_word.py', 'nativeC'),
        python('ambient_region/check.py', 'nativeC'),
        python('ambient_f32/check.py', 'nativeC', 'surfaceCompiler', 'vive'),
        python('loop_qualification/overlap.py', 'nativeC', REFERENCE_CASES),
        python('loop_plans/motion.py', 'nativeC', 'loopPlans', replay=INTEGRATION / 'loop_plans/MotionRows.lean'),
        python('ordered_loops.py', 'nativeC', REFERENCE_CASES),
        python('loop_profile.py', 'vive', 'nativeC'),
        *lane_clients(),
        python('bfloat16/check.py', 'nativeC'),
        python('ieee_bits/literals.py', 'nativeC', 'vive', 'packageCore', replay=IEEE),
        *(python(f'ieee_bits/{client}.py', 'nativeC', replay=IEEE)
          for client in ('binary16', 'compact', 'int32_rows', 'integer', 'order')),
        python('channel_recurrences/check.py', 'vive', 'nativeC', REFERENCE_CASES), python('loop_report.py', 'vive'),
    ],
    'stdlib-storage': [
        python(CORE / 'std/tests/storage/check.py', 'nativeC', REFERENCE_CASES),
        python(CORE / 'std/tests/byte_buffer/check.py', 'nativeC', 'vive'),
    ],
    'stdlib-collections': [
        python(CORE / f'std/tests/collections/{name}.py', 'nativeC', replay=CORE / 'std/tests/collections/check.py')
        for name in ('sequences', 'tables', 'capacity', 'primitives')
    ],
}
SUITES['core-loops'] = SUITES['core-loop-unit'] + SUITES['core-loop-integration']


def select(names, tests, match):
    checks = list(dict.fromkeys(check for name in names for check in SUITES[name]))
    if tests:
        paths = {(ROOT / name).resolve() for name in tests}
        if missing := paths - {p for c in checks for p in c.files}:
            raise ValueError('not in the selected suites: ' + ', '.join(map(str, sorted(missing))))
        checks = [c for c in checks if paths.intersection(c.files)]
    if match:
        pattern = match if '*' in match else f'*{match}*'
        checks = [c for c in checks if any(fnmatchcase(p.relative_to(ROOT).as_posix(), pattern) for p in c.files)]
    if not checks:
        raise ValueError('no checks matched the selection')
    return checks


def use_built_reader(targets, env):
    if REFERENCE_CASES in targets:
        env.setdefault('VIVE_TEST_REFERENCE_CASES', str(CORE / '.lake/build/bin' / REFERENCE_CASES))


def run_client(check):
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='vive-check-') as scratch:
        env = {'VIVE_RUST_LIB_DIR': scratch, **os.environ}
        proc = subprocess.run(check.command, cwd=check.cwd, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return check.path.relative_to(ROOT), time.monotonic() - start, proc


def run_clients(checks):
    start = time.monotonic()
    code = 0
    with ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        jobs = [pool.submit(run_client, check) for check in checks if check.command]
        for job in as_completed(jobs):
            path, seconds, proc = job.result()
            print(f'{path} exited {proc.returncode} in {seconds:.2f}s\n{proc.stdout}', flush=True)
            code = code or proc.returncode
    noun = 'client' if len(jobs) == 1 else 'clients'
    print(f'{len(jobs)} {noun} in {time.monotonic() - start:.2f}s')
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names', nargs='+', choices=SUITES)
    parser.add_argument('--test', nargs='+', action='extend', default=[])
    parser.add_argument('--match')
    args = parser.parse_args()
    try:
        checks = select(args.names, args.test, args.match)
    except ValueError as error:
        parser.error(str(error))
    targets = dict.fromkeys(t for check in checks for t in check.targets)
    if targets:
        start = time.monotonic()
        code = subprocess.call(['lake', 'build', *targets], cwd=CORE)
        if code:
            return code
        print(f'Build and Lean unit checks in {time.monotonic() - start:.2f}s', flush=True)
    use_built_reader(targets, os.environ)
    # Resolve the host compiler before lake env prepends its own toolchain.
    cc = os.environ.get('CC', 'cc')
    os.environ['CC'] = shutil.which(cc) or cc
    return run_clients(checks)


if __name__ == '__main__':
    sys.exit(main())
