"""Measure the serial indexed rewrite and its private traversal bridge (Linux)."""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def oracle(data, origin, route='bridge'):
    answer = bytearray()
    for index, prior in enumerate(data, origin):
        if route == 'zero':
            index = 0
        elif route == 'truncated':
            index %= 256
        high, low = divmod(index, 256)
        answer.append((0 if route == 'ignore-prior' else prior) ^ low ^ (high % 256))
    return bytes(answer)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tools-core', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--wheel-compiler', type=Path,
                        help='use this shipped compiler for Surface admission, Core check and native export')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--cc', default='clang-18')
    args = parser.parse_args()
    out, tools_core, lake = (p.resolve() for p in (args.output, args.tools_core, args.lake))
    out.mkdir(parents=True)  # Do not overwrite a previous receipt.
    report = dict(status='running', commands=[], reference=[], native=[])

    def run(label, command, *, cwd=out, stdin=None):
        argv = list(map(str, command))
        result = subprocess.run(argv, cwd=cwd, input=stdin, capture_output=True, timeout=90)
        (out / (label + '.stdout')).write_bytes(result.stdout)
        (out / (label + '.stderr')).write_bytes(result.stderr)
        report['commands'].append(dict(label=label, argv=argv, exit=result.returncode))
        require(result.returncode == 0, f'{label}: exit {result.returncode}')
        return result

    try:
        compiler, checker, exporter, declarations = (tools_core / '.lake/build/bin' / name for name in
                                                      ('surfaceCompiler', 'vive', 'nativeC', 'declarations'))
        if args.wheel_compiler:
            wheel = args.wheel_compiler.resolve(strict=True)
            frontend, check_core, native_core = [wheel, 'surface'], [wheel], [wheel]
            binaries = [wheel]
        else:
            frontend, check_core, native_core = [compiler], [checker], [exporter]
            binaries = [compiler, checker, exporter, declarations]
        emitter = CORE / 'bench/defradb-slices/Emit.lean'
        actor = emitter.with_name('spawn_refusal.c')
        provider = HERE.parents[1] / 'mutable-bytes/provider.vive'
        reference = HERE.parents[1] / 'byte-stores/Reference.lean'
        source = HERE / 'rewrite.vive'
        packet = json.loads((HERE / 'cases.json').read_text())
        paths = [Path(__file__).resolve(), source, HERE/'host.rs', HERE/'cases.json', provider,
                 reference, emitter, actor, CORE/'Vive/ScopedTraversal.lean',
                 tools_core/'.lake/build/lib/lean/Vive/ScopedTraversal.olean',
                 *sorted((CORE/'runtime').glob('*.h')), lake, *binaries]
        report['input_sha256'] = {str(path): digest(path) for path in paths}
        for label, cwd in [('revision', ROOT), ('tool_checkout', tools_core)]:
            report[label] = run(label, ['git', 'rev-parse', 'HEAD'], cwd=cwd).stdout.decode().strip()
        for name, binary in [('lake', lake), ('cc', args.cc), ('rustc', 'rustc')]:
            report[name] = run(name, [binary, '--version']).stdout.decode().splitlines()[0]
        cpus = sorted(os.sched_getaffinity(0))[:4]
        require(len(cpus) == 4, 'the launch packet requires four CPUs')
        options = ['--core-library', provider]
        if not args.wheel_compiler:
            options += ['--core-query', 'compiled', '--lake', lake]
        run('source', [*frontend, 'check', source, *options], cwd=tools_core)
        mutation = 'prior ^ mask'
        original = source.read_text()
        require(original.count(mutation) == 1, 'ignore-prior mutation site differs')
        ignored = out / 'ignore-prior.vive'
        ignored.write_text(original.replace(mutation, 'mask'))
        (out / 'generated.rs').write_bytes(run('render', [lake, 'env', 'lean', '--run', emitter],
                                               cwd=tools_core).stdout)
        (out / 'host.rs').write_bytes((HERE / 'host.rs').read_bytes())
        run('actor', [args.cc, '-std=c11', '-c', actor, '-o', 'actor.o'])
        run('archive', ['ar', 'rcs', 'librefusal.a', 'actor.o'])

        def export(mode, entry, path, label):
            core = out / (label + '.core')
            run(label+'-emit', [*frontend, 'emit-core-export', path, '--entry', entry, '--export-name', entry,
                                '--calls', mode, *options, '--output', core], cwd=tools_core)
            run(label+'-check', [*check_core, 'check', core])
            symbol = 'vive_' + entry
            result = run(label+'-export', [*native_core, 'export', core, entry, symbol]).stdout
            require(re.search(rb'^bool ' + symbol.encode() + rb'\(uint8_t \*\w+, size_t \w+, uint64_t \w+, '
                              rb'uint64_t \*\w+, uint64_t \*\w+\) \{$', result, re.M), 'unexpected pointer ABI')
            unit = out / (label+'.c')
            unit.write_bytes(result)
            obj = out / (label+'.o')
            run(label+'-cc', [args.cc, '-std=c11', '-O2', '-I', CORE/'runtime', '-c', unit, '-o', obj])
            return core, obj

        def link(label, *objects):
            binary = out / (label+'.bin')
            run(label+'-link', ['rustc', '--edition=2021', '-O', 'host.rs', '-o', binary, f'-Lnative={out}',
                                '-lstatic:+whole-archive=refusal', *[f'-Clink-arg={obj}' for obj in objects],
                                '-Clink-arg=-Wl,--wrap=pthread_create'])
            return binary

        origin = packet['origin']
        tile, literal = bytes(packet['input_tile']), bytes(packet['serial_after'])
        n = packet['length']
        before = (tile * ((n + len(tile) - 1) // len(tile)))[:n]
        after = oracle(before, origin)
        require(after[:len(tile)] == literal, 'literal serial oracle differs')
        for row in packet['witnesses']:
            off = row['offset']
            require((origin+off, before[off], after[off]) == (row['logical'], row['prior'], row['after']),
                    f'literal one-pass witness differs at {off}')
        prefix, suffix = bytes(packet['prefix']), bytes(packet['suffix'])

        def ref(label, core, entry, cases):
            tape = out / (label+'.json')
            tape.write_text(json.dumps([dict(id=str(i), bytes=list(data), inputs=[start], mutable=True)
                                        for i, (data, start, _, _) in enumerate(cases)]))
            observed = json.loads(run(label, [lake, 'env', 'lean', '--run', reference, core, entry, tape],
                                      cwd=tools_core).stdout)
            require(len(observed) == len(cases), label+': Reference row count')
            for i, ((_, _, expected, word), row) in enumerate(zip(cases, observed)):
                require((row['id'], row['ok'], row['fault'], row['bytes'], row['words'], row['elements_held']) ==
                        (str(i), True, None, list(expected), [0, word], 0), label+': Reference row '+str(i))
            report['reference'].append(dict(label=label, rows=len(cases)))
            return observed

        def native(label, binary, route, history, data, expected):
            result = run(label, ['taskset', '-c', ','.join(map(str, cpus)), binary, route, origin, history['budget']],
                         stdin=prefix + data + suffix)
            counts = list(map(int, result.stderr.split()))
            require(counts == [4, history['attempts'], history['started']], label+': launch history differs')
            require(result.stdout == prefix + expected + suffix, label+': byte or canary differs')
            report['native'].append(dict(label=label, bytes=len(data), launches=counts))
            return result.stdout[len(prefix):-len(suffix)]

        for mode in ('inline', 'shared'):
            serial, serial_obj = export(mode, 'rewrite', source, mode+'-serial')
            visit, visit_obj = export(mode, 'visit', source, mode+'-visit')
            binary = link(mode, serial_obj, visit_obj)
            first = ref(mode+'-ref-forward', serial, 'rewrite', [(tile, origin, literal, len(tile))])[0]
            ref(mode+'-ref-inverse', serial, 'rewrite', [(bytes(first['bytes']), origin, tile, len(tile))])
            probes = [(bytes([r['prior']]), r['logical'], bytes([r['after']]), r['after'])
                      for r in packet['witnesses']]
            # Same logical index 256, different input. Neither row can be satisfied by an index-only store.
            ref(mode+'-ref-visit', visit, 'visit', [*probes, (b'\xff', 256, b'\xfe', 254)])
            no_workers = dict(budget=0, attempts=0, started=0)
            first = native(mode+'-serial-forward', binary, 'serial', no_workers, tile, literal)
            native(mode+'-serial-inverse', binary, 'serial', no_workers, first, tile)
            for history in packet['launches']:
                label = mode+'-'+history['id']
                first = native(label+'-forward', binary, 'bridge', history, before, after)
                native(label+'-inverse', binary, 'bridge', history, first, before)

            # Keep the split, launch budget, data and normal one-pass oracle fixed in every mutant.
            _, ignore_obj = export(mode, 'visit', ignored, mode+'-ignore')
            ignore_bin = link(mode+'-ignore', serial_obj, ignore_obj)
            nested = next(h for h in packet['launches'] if h['id'] == 'nested-refused')
            for mutant in ('zero', 'truncated', 'ignore-prior'):
                compiled = ignore_bin if mutant == 'ignore-prior' else binary
                route = 'bridge' if mutant == 'ignore-prior' else mutant
                actual = native(mode+'-'+mutant+'-forward', compiled, route, nested,
                                before, oracle(before, origin, mutant))
                mismatches = sum(a != b for a, b in zip(after, actual))
                witnesses = [r['logical'] for r in packet['witnesses'] if actual[r['offset']] != r['after']]
                require(mismatches and 256 in witnesses, mutant+': normal one-pass oracle failed to discriminate')
                report['native'][-1].update(one_pass_mismatches=mismatches, literal_witness_mismatches=witnesses)
                if mutant != 'ignore-prior':
                    native(mode+'-'+mutant+'-inverse', compiled, route, nested, actual, before)
        report['status'] = 'passed'
    except (ValueError, OSError, subprocess.TimeoutExpired) as error:
        report.update(status='failed', failure=str(error))
    finally:
        (out / 'report.json').write_text(json.dumps(report, indent=2)+'\n')
    print(report['status'], report.get('failure', ''), len(report['commands']), 'commands')
    return 0 if report['status'] == 'passed' else 1


if __name__ == '__main__':
    raise SystemExit(main())
