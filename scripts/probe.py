"""Run a checked Core probe, optionally retaining a Surface export and source map."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from core.tools import input_parser


def parse_probe(prog, args, argv):
    parser = input_parser(prog)
    parser.add_argument('file', help='Vive source or saved .vir case')
    parser.add_argument('root', nargs='?', help='procedure name, inferred from a .vir case')
    parser.add_argument('words', nargs='*')
    parser.add_argument('--without', action='append', default=[])
    parser.add_argument('--runtime', type=Path, metavar='DIR', help='Vive C headers and runtime.c for this probe')
    parser.add_argument('--benchmark', help='also time a named suite workload against C++ and Rust')
    export = parser.add_argument_group('source mapping', 'Each option requests a mapped source export.')
    export.add_argument('--surface', action='store_true', help='retain the lowered Core and source map')
    export.add_argument('--calls', choices=('inline', 'shared', 'auto'), help='Surface helper lowering')
    export.add_argument('--core-library', type=Path, help='Core provider for the Surface entry')
    export.add_argument('--out-dir', type=Path, help='parent directory for the probe artifacts')
    export.add_argument('--line', type=int, help='show Core instructions mapped to this source line')
    export.add_argument('--assembly', action='store_true', help='retain compiler assembly')
    parser.add_argument('--expect', type=json.loads, default=argparse.SUPPRESS, metavar='JSON',
                        help='expected Core observation, or null to clear a saved expectation')
    parser.add_argument('--save-case', type=Path, metavar='FILE.vir',
                        help='save a replayable .vir with its inputs and observation')
    delimiter = argv.index('--') if '--' in argv else len(argv)
    parser.parse_intermixed_args(argv[:delimiter], namespace=args)
    args.words.extend(argv[delimiter + 1:])
    args.replace_inputs = bool(args.words) or delimiter < len(argv)
    args.surface = args.surface or args.assembly or any(
        value is not None for value in (args.calls, args.core_library, args.out_dir, args.line))
    if args.root is None and (args.surface or not args.file.endswith('.vir')):
        parser.error('source probes require the authored file and a procedure name')


def core_command(binary, args, source, entry, snapshot, c_file=None):
    command = [binary, 'opt', 'probe', source]
    if entry:
        command.append(entry)
    if args.runtime:
        command.extend(['--runtime', args.runtime])
    if args.line is not None:
        command.extend(['--through', 'guards'])
    for name in args.without:
        command.extend(['--without', name])
    # Omission inherits the saved expectation. JSON null explicitly clears it.
    if 'expect' in vars(args):
        command.extend(['--expect', json.dumps(args.expect)])
    if snapshot:
        command.extend(['--save-case', snapshot])
    if c_file:
        command.extend(['--save-c', c_file])
    if args.replace_inputs:
        command.extend(['--', *args.words])
    return command


def run_probe(root, binary, lake, args, env):
    if args.surface:
        surface_probe(root, binary, args, env)
    else:
        command = core_command(binary, args, args.file, args.root, args.save_case)
        subprocess.run(command, env=env, check=True)
    if args.benchmark:
        experiment = [item for name in args.without for item in ('--after-without', name)]
        baseline = ['--before', root] if experiment else []
        subprocess.run([root/'benchmarks/bench', 'run', args.benchmark, '--after', root, '--lake', lake,
                        *baseline, *experiment], env=env, cwd=root, check=True)


def surface_probe(root, binary, args, env):
    from surface.tools.native_frontend import entry_path

    cwd = Path.cwd()
    source = entry_path(args.file, cwd).resolve()
    parent = args.out_dir.resolve() if args.out_dir else None
    if parent:
        parent.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix='vive-probe-', dir=parent))
    print(f'Probe artifacts in {directory}', file=sys.stderr)
    core = directory/'entry.vive'
    mapping = directory/'source-map.json'
    snapshot = args.save_case.resolve() if args.save_case else directory/'entry.vir'
    c_file = directory/'entry.c'
    report = dict(source=str(source), entry=args.root, inputs=args.words, core=str(core),
                  sourceMap=str(mapping), snapshot=str(snapshot), c=str(c_file), calls=args.calls or 'inline', disabled=args.without)
    if 'expect' in vars(args):
        report['expected'] = args.expect
    options = ['--calls', report['calls']]
    if args.core_library:
        report['provider'] = str(entry_path(args.core_library, cwd).resolve())
        options.extend(['--core-library', report['provider']])
    command = [root/'surface/vive', 'emit-core-export', source, '--entry', args.root,
               '--output', core, '--map', mapping, *options]

    def run(stage, argv, *, check=True):
        report['stage'] = stage
        proc = subprocess.run(argv, env=env, capture_output=True, text=True)
        sys.stderr.write(proc.stderr)
        if proc.returncode:
            report['exitCode'] = proc.returncode
            if proc.stderr:
                report['diagnostic'] = proc.stderr.strip()
            if check:
                proc.check_returncode()
        return proc

    try:
        start = time.perf_counter_ns()
        run('surface', command)
        report['surfaceExportProcessNs'] = time.perf_counter_ns() - start
        mapped = json.loads(mapping.read_text())
        if 'call_selection' in mapped:
            report['callSelection'] = mapped['call_selection']
        if args.line is not None:
            lines = core.read_text().splitlines()
            # Value exports use a short name or omit it. Frames use the full path.
            origins = {None, mapped['source'], str(source)}
            report['mappedInstructions'] = [
                dict(row, instruction=lines[row['core_line']-1].strip())
                for row in mapped['mappings']
                if row['line'] == args.line and row.get('source') in origins]
        command = core_command(binary, args, core, mapped['core_entry'], snapshot, c_file)
        # A mismatch exits with an error and includes both observations on stdout.
        result = run('core-probe', command, check=False)
        if not result.stdout.strip():
            result.check_returncode()
        report.update(json.loads(result.stdout))
        if args.line is not None:
            # PCs identify operations in the admitted worker, while the source map
            # identifies lines in the generated file. Join by the original location.
            facts = report.pop('solver')
            by_location = {row['location']: row for row in facts['guards']}
            report['boundsAvailableInProduction'] = facts['boundsAvailableInProduction']
            for row in report['mappedInstructions']:
                guard = by_location.get(f"{core}:{row['core_line']}")
                if guard:
                    row['guard'] = {'pc': guard['pc'], 'decision': guard['decision'],
                                    'leftUpper': guard['left']['upper'], 'rightUpper': guard['right']['upper']}
        if args.assembly:
            assembly = directory/'entry.s'
            runtime = args.runtime or root/'core/runtime'
            run('assembly', [env['CC'], '-std=c11', '-O3', '-pthread', '-I', runtime,
                             '-S', c_file, '-o', assembly])
            report['assembly'] = str(assembly)
        report['stage'] = 'complete'
        if result.returncode:
            raise SystemExit(result.returncode)
    finally:
        output = json.dumps(report, indent=2)
        (directory/'report.json').write_text(output + '\n')
        print(output)
