"""Normal Source/Core/Reference/native UTF-8 gate over frozen literal histories."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer import byte_tape
from surface.tools.provider_snapshot import decode


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def entries():
    frozen = json.loads((HERE / 'CASES.json').read_text())
    require(len(frozen['validation']) == 33 and len(frozen['windows']) == 6,
            'require the original 33 validation and six window histories')

    def case(row, *, boolean=False):
        data = bytes.fromhex(row['data'])
        words = row['words']
        if boolean:
            words = [int(words[0] == 0)]
        return byte_tape.Case(row['id'], data, tuple(row.get('inputs', [])),
                              None if words is None else tuple(words), data)

    return [byte_tape.Entry('validate', False, 3, [case(row) for row in frozen['validation']]),
            byte_tape.Entry('window', False, 3, [case(row) for row in frozen['windows']]),
            byte_tape.Entry('valid', False, 1, [case(row, boolean=True) for row in frozen['validation']])]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--revision', required=True, help='authorized stable HEAD for this run')
    parser.add_argument('--cc', default='gcc')
    parser.add_argument('--modules', action='store_true',
                        help='qualify the frozen imported client with canonical std.utf8; reuses the original histories')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()

    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()

    head = git('rev-parse', 'HEAD')
    require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    guarded = [Path(name) for name in git('ls-files', 'core', 'surface/compiler', 'surface/tools').splitlines()
               if Path(name).suffix in ('.py', '.lean', '.vive', '.h', '.c', '.json', '.toml')]
    guarded += [Path('core/lean-toolchain'), Path('surface/vive'), Path(__file__).relative_to(ROOT),
                Path('surface/tests/cross_layer/byte_tape.py'), byte_tape.REFERENCE.relative_to(ROOT)]
    guarded += [path.relative_to(ROOT) for path in HERE.rglob('*') if path.is_file() and '__pycache__' not in path.parts]
    if args.modules:
        guarded.append(Path('surface/std/utf8.vive'))
    guarded = sorted(set(guarded))
    require(not git('status', '--porcelain', '--', *map(str, guarded)), 'guarded input sources must be committed and clean')
    freezes = [('1e1b1e4b9', [HERE / 'CASES.json', HERE / 'PROVIDER.json']),
               ('c4f6ca93c', [HERE / 'source.vive', *sorted((HERE / 'controls').glob('*'))])]
    if args.modules:
        freezes.append(('5c83348da', [HERE / 'modules/client.vive']))
    for pin, paths in freezes:
        for path in paths:
            if path.is_file():
                original = subprocess.check_output(['git', 'show', f'{pin}:{path.relative_to(ROOT)}'], cwd=ROOT)
                require(path.read_bytes() == original, f'frozen fixture changed: {path}')
    identities = {str(path): digest(ROOT / path) for path in guarded}
    tool_paths = {name: byte_tape.TOOLS / name for name in ('vive', 'nativeC', 'declarations')}
    cc = shutil.which(args.cc)
    require(cc is not None, 'C compiler unavailable')
    tool_paths.update(lake=lake, lean=lake.parent / 'lean', cc=Path(cc))
    tools = {name: dict(path=str(path), sha256=digest(path)) for name, path in tool_paths.items()}
    report = dict(status='running', revision=head,
        profile='normal-imported-std.utf8' if args.modules else 'normal-standalone-core-prototype',
        cohort=dict(validation='33 original literals reused' if args.modules else '33 original independent literals',
            windows='six original literals reused' if args.modules else 'six original independent literals',
            boolean='same 33 validation histories projected to Bool; no additional holdouts',
            provider_controls='four original expectations reused through the selected Source profile',
            new_independent_histories=0 if args.modules else 39),
        module_freeze='5c83348da' if args.modules else None,
        core_tool_build_provenance=dict(status='unknown-prebuilt',
            statement='Exact executable bytes captured by hash; build revision is unknown. Provider loaded-source pins do not certify these executable builds.'),
        oracle_freeze='1e1b1e4b9', source_and_provider_controls='c4f6ca93c', inputs=identities,
        tools=tools, commands=[], reference=[], native=[], providers=[], controls=[], retired_binaries=[],
        limits='33 independent validation plus six window histories. valid reuses the same 33; provider controls are separate. Captured sources and prebuilt executable hashes with unknown build provenance; no fresh or matching-Core-build claim, native theorem, performance or whole-agent gain.')
    if args.modules:
        report['limits'] = ('Imported std.utf8 qualification reuses all 33 validation and six window literals, '
            'plus the same 33 Bool projections and four separate provider controls; no new independent holdouts. '
            'Captured sources and prebuilt executable hashes with unknown build provenance; no fresh or matching-Core-build '
            'claim, native theorem, performance or whole-agent gain. The earlier standalone runtime is unchanged.')
    staged_identities = {}
    project_source = HERE / 'source.vive'

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(out / 'report.json')

    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed during qualification')
        require(all(digest(ROOT / name) == value for name, value in identities.items()), 'captured input changed')
        require(all(digest(Path(name)) == value for name, value in staged_identities.items()), 'staged Source project changed')
        require(all(digest(tool_paths[name]) == value['sha256'] for name, value in tools.items()), 'execution tool changed')

    def run(argv, cwd=ROOT):
        guard()
        try:
            result = subprocess.run(list(map(str, argv)), cwd=cwd, text=True, capture_output=True, timeout=600)
        except subprocess.TimeoutExpired:
            report['commands'].append(dict(argv=list(map(str, argv)), cwd=str(cwd), outcome='timeout'))
            save()
            raise
        report['commands'].append(dict(argv=list(map(str, argv)), cwd=str(cwd), returncode=result.returncode,
                                        stdout=result.stdout, stderr=result.stderr))
        save()
        require(result.returncode == 0, f'command exited {result.returncode}: {result.stderr[-3000:]}')
        guard()
        return result.stdout

    current_provider = None

    def source_run(argv, cwd=ROOT):
        argv = list(argv)
        if Path(argv[0]) == ROOT / 'surface/vive':
            argv += ['--core-library', current_provider, '--core-query', 'compiled', '--lake', lake]
        return run(argv, cwd)

    def snapshot(provider, pin=None):
        envelope = json.loads(run([byte_tape.TOOLS / 'declarations', '--snapshot', provider]))
        captured = decode(provider, envelope)
        for name, text in captured.sources:
            path = Path(name).relative_to(ROOT)
            require(str(path) in identities, 'provider import outside captured source set')
            if pin is not None:
                expected = subprocess.check_output(['git', 'show', f'{pin}:{path}'], cwd=ROOT)
                require(text.encode() == expected, f'provider source differs from pin: {path}')
            target = out / 'captured' / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
        report['providers'].append(dict(provider=str(provider), revision=captured.revision,
            git_reviewed_against=pin, interface=captured.interface, sources=[name for name, _ in captured.sources]))
        save()

    def execute(provider, selected, directory, bucket):
        nonlocal current_provider
        current_provider = provider
        report['reference'], report['native'] = [], []
        for entry in selected:
            source_run([ROOT / 'surface/vive', 'api', project_source, '--entry', entry.name])
        byte_tape.check(project_source, selected, directory, lake=lake, cc=cc, report=report, save=save)
        guard()
        result = dict(reference=report['reference'], native=report['native'])
        report[bucket] = result
        save()
        return result

    byte_tape.run = source_run
    save()
    try:
        for name in guarded:
            target = out / 'captured' / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, target)
        if args.modules:
            project_source = out / 'project/client.vive'
            for source, target in [(HERE / 'modules/client.vive', project_source),
                                   (ROOT / 'surface/std/utf8.vive', out / 'project/std/utf8.vive')]:
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(source, target)
                staged_identities[str(target)] = digest(target)
                require(staged_identities[str(target)] == identities[str(source.relative_to(ROOT))],
                        'staged Source differs from captured original')
            report['staged_project'] = dict(entry=str(project_source), inputs=staged_identities)
            save()
        run([cc, '--version'])
        run([lake, 'env', 'lean', '--version'], CORE)
        provider = json.loads((HERE / 'PROVIDER.json').read_text())
        actual = ROOT / provider['entry']
        snapshot(actual, provider['revision'])
        real = execute(actual, entries(), out / 'real', 'real')
        require(len(real['reference']) == 144 and len(real['native']) == 288, 'complete real and reused-projection comparisons')
        controls = json.loads((HERE / 'controls/CASES.json').read_text())['controls']
        require(len(controls) == 4, 'four separately frozen control expectations')
        for index, row in enumerate(controls):
            control = HERE / 'controls' / row['provider']
            snapshot(control)
            data = bytes.fromhex(row['data'])
            wrong_length = row['provider'] == 'wrong-length.vive'
            # This predicts the intentionally faulty provider for full execution;
            # its unchanged original literal is compared separately below.
            words = [0, 1, 0] if wrong_length else row['words']
            selected = [byte_tape.Entry(row['entry'], False, 1 if row['entry'] == 'valid' else 3,
                [byte_tape.Case('control-' + str(index), data, (), None if words is None else tuple(words), data)])]
            result = execute(control, selected, out / ('control-' + str(index)), 'last_control')
            require(len(result['reference']) == 2 and len(result['native']) == 4, 'complete control comparisons')
            receipt = dict(frozen=row, **result)
            if wrong_length:
                require(row['words'] == [0, 0, 0], 'original empty literal must remain unchanged')
                pairs = [dict(original_literal=row['words'], actual=record['observed']['words'])
                         for record in result['reference']]
                pairs += [dict(original_literal=row['words'], actual=record['raw_outputs']) for record in result['native']]
                require(len(pairs) == 6 and all(pair['actual'] == [0, 1, 0] and pair['actual'] != pair['original_literal']
                                               for pair in pairs), 'original literal must detect all six wrong-length observations')
                receipt.update(intentionally_faulty_provider_execution_expectation=[0, 1, 0], detected_mismatches=pairs)
            report['controls'].append(receipt)
            save()
        guard()
        report.update(status='passed', independent_validation_histories=0 if args.modules else 33,
                      independent_window_histories=0 if args.modules else 6,
                      reused_boolean_histories=33, real_reference_observations=144, real_native_observations=288,
                      control_reference_observations=8, control_native_observations=16)
        if args.modules:
            report.update(reused_validation_histories=33, reused_window_histories=6)
        save()
        print('PASS:144 Reference/288 native real observations; 8/16 separate provider controls; 33 Bool histories reused')
    except BaseException as error:
        report.update(status='failed', error=repr(error))
        save()
        raise
    finally:
        # All ctypes calls have returned; these are this run's private products.
        for path in sorted(out.rglob('*.so')):
            info = path.stat()
            report['retired_binaries'].append(dict(path=str(path), logical_bytes=info.st_size,
                allocated_bytes=info.st_blocks * 512, sha256=digest(path)))
            path.unlink()
        save()


if __name__ == '__main__':
    main()
