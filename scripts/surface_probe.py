"""Bridge a Surface entry and source map to the existing checked Core probe."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def probe(root, binary, lake, args, env, flags):
    source = Path(args.file).resolve()
    parent = args.out_dir.resolve() if args.out_dir else None
    if parent:
        parent.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix='vive-probe-', dir=parent))
    print(f'Probe artifacts in {directory}', file=sys.stderr)
    core = directory/'entry.vive'
    mapping = directory/'source-map.json'
    snapshot = directory/'entry.vir'
    c_file = directory/'entry.c'
    report = dict(source=str(source), entry=args.root, inputs=args.words, core=str(core),
                  sourceMap=str(mapping), snapshot=str(snapshot), c=str(c_file), calls=args.calls or 'inline', disabled=args.without)
    if args.expect is not None:
        report['expected'] = args.expect
    options = ['--calls', args.calls or 'inline']
    if args.core_library:
        options.extend(['--core-library', args.core_library.resolve(), '--core-query', 'compiled', '--lake', lake])
        report['provider'] = str(args.core_library.resolve())
    command = [root/'surface/vive', 'emit-core-export', source, '--entry', args.root,
               '--output', core, '--map', mapping, *options]
    try:
        report['stage'] = 'surface'
        start = time.perf_counter_ns()
        lowered = subprocess.run(command, env=env, capture_output=True, text=True)
        if lowered.returncode:
            report['diagnostic'] = lowered.stderr.strip()
            print(lowered.stderr, file=sys.stderr, end='')
            lowered.check_returncode()
        report['surfaceExportProcessNs'] = time.perf_counter_ns() - start
        if args.line is not None:
            mapped = json.loads(mapping.read_text())
            lines = core.read_text().splitlines()
            report['mappedInstructions'] = [
                dict(row, instruction=lines[row['core_line']-1].strip())
                for row in mapped['mappings'] if row['line'] == args.line
                and (not row.get('source') or Path(row['source']).resolve() == source
                     or row['source'] == source.name)]
        report['stage'] = 'core-admission'
        subprocess.run([binary, 'opt', 'repro', core, 'surface_export', '--out', snapshot],
                       env=env, check=True, stdout=sys.stderr)
        if args.line is not None:
            # PCs identify operations in the admitted worker, while the source map
            # identifies lines in the generated file. Join by the original location.
            report['stage'] = 'guard-inspection'
            inspected = subprocess.check_output(
                [binary, 'opt', 'inspect', core, 'surface_export', '--through', 'guards', '--json', *flags],
                env=env, text=True)
            facts = json.loads(inspected)['solver']
            by_location = {row['location']: row for row in facts['guards']}
            report['boundsAvailableInProduction'] = facts['boundsAvailableInProduction']
            for row in report['mappedInstructions']:
                guard = by_location.get(f"{core}:{row['core_line']}")
                if guard:
                    row['guard'] = {'pc': guard['pc'], 'decision': guard['decision'],
                                    'leftUpper': guard['left']['upper'], 'rightUpper': guard['right']['upper']}
        report['stage'] = 'core-probe'
        result = subprocess.run([binary, 'opt', 'probe', core, 'surface_export', '--save-c', c_file, *flags,
                                 '--', *args.words], env=env, stdout=subprocess.PIPE, text=True)
        if not result.stdout.strip():
            result.check_returncode()
        report.update(json.loads(result.stdout))
        observations = ('reference', 'native') if args.expect is not None else ()
        first = next((stage for stage in observations if report[stage] != args.expect), None)
        report['firstMismatch'] = first or ('native' if not report['match'] else None)
        if args.assembly:
            assembly = directory/'entry.s'
            subprocess.run([env['CC'], '-std=c11', '-O3', '-I', root/'core/runtime',
                            '-S', c_file, '-o', assembly], env=env, check=True)
            report['assembly'] = str(assembly)
        report['stage'] = 'complete'
        result.check_returncode()
        if first:
            raise SystemExit(1)
    finally:
        output = json.dumps(report, indent=2)
        (directory/'report.json').write_text(output + '\n')
        print(output)
