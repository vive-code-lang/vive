"""Build the prerequisites of the selected Core checks together, then run their independent clients."""
import os
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import shutil
import subprocess
import sys
import time

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
INTEGRATION = CORE / 'tests/integration'
LOOP_UNITS = ['+unit.' + p.stem for p in sorted((CORE / 'tests/unit').glob('Loop*.lean'))]

PROOFS = [
    CORE / 'bench/declarations/Visibility.lean',
    CORE / 'examples/check-service.lean',
    CORE / 'examples/check-interleaving.lean',
]

# Build targets include compile-time unit checks. Every integration runs fresh.
SUITES = {
    'core-formal': (['Vive', 'viveLsp', 'vive', 'viveCoverage', '+unit.CoreTyping', '+unit.ReferenceOwnership', '+unit.SurfaceInference'], [
        (ROOT / 'scripts/check_lean.py', '--with-core'),
        *PROOFS, CORE / 'std/tests/sync/Arena.lean', 'tooling/programs.py', 'tooling/Correspondence.lean', 'tooling/SurfacePrograms.lean',
        'tooling/Linking.lean', 'tooling/NativeTransfers.lean', 'integers/Rendered.lean', 'foreign_callback/Ownership.lean',
        'checked_optimizer/Elision.lean', (CORE / 'bench/concurrency/network-effects/replay.py', '--proof-only'),
    ]),
    'core-packages': (['packageCore', 'nativeC', 'surfaceCompiler', 'vive'], [
        'packages/check.py', 'packages/scoped_imports.py', 'packages/returned_indices.py', 'packages/edit_plans.py',
        'packages/mixed_check.py', 'packages/mixed_oracle.py',
        ROOT / 'surface/tests/package-interop/task-projection/check.py', 'packages/Effects.lean',
    ]),
    'core-differential': (['vive', 'nativeC', 'declarations'], [
        'linked_calls.py', 'differential/check.py',
        *((CORE / 'bench/foreign' / view / 'check.py', '--cc', os.getenv('CC', 'clang'))
          for view in ('readonly-view', 'writable-view')),
    ]),
    'core-tooling': (['nativeC', 'packageCore', 'viveLsp', 'vive', 'viveCoverage', '+unit.CoreTyping', '+unit.ReferenceOwnership'], [
        'tooling/Correspondence.lean', 'tooling/SurfacePrograms.lean', 'tooling/Linking.lean', 'tooling/NativeTransfers.lean',
        'tooling/inspection.py', 'tooling/edits.py', 'tooling/holes.py',
        'tooling/debug.py', 'tooling/package_debug.py', 'tooling/lsp.py', 'tooling/project_lsp.py',
    ]),
    'core-word-unit': (['+unit.WordSSA'], []),
    'core-byte-unit': (['+unit.Difference'], []),
    'core-loop-unit': (LOOP_UNITS, []),
    'core-byte-integration': (['nativeC', 'declarations', 'Vive.Core.Optimize.ElisionProof'], [
        'fixed_byte_reads.py', 'named_byte_fields.py', 'checked_optimizer/Elision.lean',
    ]),
    'core-source-forms': (['vive', 'viveCoverage', 'nativeC', 'surfaceCompiler', 'packageCore', '+unit.SurfaceInference'], [
        'typed_modules/check.py', 'typed_modules/packages.py', 'callable/check.py', 'callable/packages.py',
        'integers/check.py', 'objects/check.py', 'object_views/check.py', 'object_providers/check.py',
        'foreign_callback/check.py', 'open_interface/check.py', 'allocators/check.py',
        'source_forms/check.py', 'source_forms/frame_places.py', 'source_forms/logical_calls.py',
        'source_forms/hex.py', 'source_forms/propagate.py', 'source_forms/word_or.py',
    ]),
    'core-host-integration': (['nativeC', '+unit.HostTransport', 'Vive.Core.Reference.Provider.CallbackAssets', 'Vive.Core.Reference.Provider.Shared', 'Vive.Examples.DurableKV.Journal', 'Vive.Editor.Project'], [
        'foreign_callback/Ownership.lean', 'host_views.py', 'host_storage/check.py',
        'host_text/check.py', 'scan_views.py', 'initialization/check.py',
    ]),
    'core-linked-calls': (['vive', 'viveCoverage', 'nativeC', 'declarations', 'Vive.Core.Destination.Steps', 'Vive.Deadlock.Effects'], [
        CORE / 'std/tests/sync/Projection.lean', (CORE / 'bench/concurrency/network-effects/replay.py', '--proof-only'),
        'linked_calls.py', 'requirements/check.py', 'place_values/check.py', CORE / 'std/tests/sync/check.py',
    ]),
    'core-loop-integration': (['vive', 'nativeC', 'Vive.Core.Optimize.Loops.Lanes.Proof'], [
        ('checked_optimizer/OrderedMaps.lean', 'tests/fixtures/media/pcm.vive'),
        'ordered_loops/Guards.lean',
        ('loop_plans/Reference.lean', '../benchmarks/studies/core/checked_lanes/fixtures/byte/multiview.vive'),
        'loop_plans/AffineExits.lean', 'loop_plans/CallAccess.lean', 'loop_storage.lean',
        ('loop_affine/Plans.lean', 'tests/integration/loop_affine/kernels.vive'),
        'loop_affine/check.py', 'loop_affine/rank.py', 'loop_qualification/refusing_nest.py',
        'loop_qualification/linear_fold.py', 'loop_qualification/packed_word.py',
        'ambient_region/check.py', 'loop_qualification/overlap.py',
        'loop_plans/motion.py', 'ordered_loops.py', 'loop_profile.py', 'typed_lanes/check.py',
        'bfloat16/check.py', 'ieee_bits/check.py',
        'channel_recurrences/check.py', 'loop_report.py',
    ]),
    'stdlib-storage': (['nativeC', 'vive'], [CORE / 'std/tests/storage/check.py', CORE / 'std/tests/byte_buffer/check.py']),
    'stdlib-collections': (['nativeC'], [CORE / 'std/tests/collections/check.py']),
}


def run_client(client):
    path, args = (client[0], client[1:]) if isinstance(client, tuple) else (client, ())
    path = INTEGRATION / path
    if path.suffix == '.lean':
        entry = [] if path in PROOFS else ['--run']
        command = ['lake', 'env', 'lean', *entry, path.relative_to(CORE), *args]
        cwd = CORE
    else:
        command = [sys.executable, path, *args]
        cwd = ROOT
    start = time.monotonic()
    proc = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return path.relative_to(ROOT), time.monotonic() - start, proc


def main(names):
    build = []
    clients = []
    for name in names:
        suites = ('core-loop-unit', 'core-loop-integration') if name == 'core-loops' else (name,)
        for suite in suites:
            targets, cases = SUITES[suite]
            build.extend(targets)
            clients.extend(cases)
    start = time.monotonic()
    code = subprocess.call(['lake', 'build', *dict.fromkeys(build)], cwd=CORE)
    if code:
        return code
    built = time.monotonic()
    print(f'Build and Lean unit checks in {built - start:.2f}s', flush=True)
    # Resolve the host compiler before lake env prepends its own toolchain.
    cc = os.environ.get('CC', 'cc')
    os.environ['CC'] = shutil.which(cc) or cc
    with ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        jobs = [pool.submit(run_client, client) for client in dict.fromkeys(clients)]
        for job in as_completed(jobs):
            path, seconds, proc = job.result()
            print(f'{path} exited {proc.returncode} in {seconds:.2f}s\n{proc.stdout}', flush=True)
            code = code or proc.returncode
    print(f'{len(jobs)} clients in {time.monotonic() - built:.2f}s')
    return code


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
