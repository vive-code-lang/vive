"""Exercise immutable byte anchors with the native compiler, Rust and the Core interpreter."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
ROOTS = ('raw_first', 'raw_window', 'raw_related_window', 'raw_mutable_input', 'refusal_first')


def main():
    p = argparse.ArgumentParser()
    p.add_argument('out', type=Path)
    p.add_argument('--bin', type=Path, default=CORE / '.lake/build/bin')
    p.add_argument('--clang', default='clang-18')
    p.add_argument('--rustc', default='rustc')
    p.add_argument('--lean', default='lean')
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    calls = []

    def run(name, argv, status=0, diagnostic=''):
        argv = list(map(str, argv))
        result = subprocess.run(argv, cwd=CORE, capture_output=True, text=True)
        (out / (name + '.out')).write_text(result.stdout)
        (out / (name + '.err')).write_text(result.stderr)
        calls.append({'name':name, 'argv':argv, 'status':result.returncode})
        (out/'commands.json').write_text(json.dumps(calls,indent=2)+'\n')
        if result.returncode != status or diagnostic not in result.stderr + result.stdout:
            raise RuntimeError((name, result.returncode, result.stderr[-800:], result.stdout[-250:]))
        return result.stdout

    source = HERE / 'raw-view.vive'
    check, native = args.bin / 'vive', args.bin / 'nativeC'
    run('accepted', [check, 'check', source])
    run('proof', [args.lean, HERE / 'Positions.lean'])
    units = {}
    for root in ROOTS:
        unit = out / (root + '.c')
        unit.write_text(run(root, [native, 'export', source, root, 'vive_' + root]))
        units[root] = unit
    paired = HERE/'paired-views.vive'
    pair_unit = out/'right_first.c'
    pair_unit.write_text(run('right_first', [native, 'export', paired, 'right_first', 'vive_right_first']))
    units['right_first'] = pair_unit

    import_source = 'import ' + os.path.relpath(source, out) + '\n'
    crossed = 'a scoped position requires its original byte view'
    variants = [(HERE/'projected-open.vive', crossed), (HERE/'projected-read.vive', crossed)]
    extra = {
        'projected-refusal': (crossed, """
proc bad in data:bytes i:word n:word result?:word ok = result err =
  locals pos:Utf8Bytes@data
  call inverted_view data[i,n] pos -> fail have
have:
  call utf8_byte data pos i result else empty
  drop pos
  return ok
empty:
  drop pos
fail:
  return err
end
"""),
        'sibling': ('scoped record belongs to a different view', """
proc bad in a:bytes b:bytes i:word result?:word ok = result err =
  locals pos:Utf8Bytes@a prefix:word error:word
  call utf8_bytes a pos prefix error else refused
  call utf8_byte b pos i result else empty
  drop pos
  return ok
empty:
  drop pos
refused:
  return err
end
"""),
        'mutable-root': ('needs bytes', """
proc bad in data:mutbytes result?:word ok = result err =
  locals pos:Utf8Bytes@data
  set result 0
  return ok
end
"""),
        'stored-bytes': ('cannot be stored', """
private record Stored view:bytes
proc bad in result?:word ok result err -
  set result 0
  return ok
end
"""),
    }
    for name, (reason, body) in extra.items():
        f = out / (name + '.vive')
        f.write_text(import_source + body)
        variants.append((f, reason))
    for case, reason in variants:
        run(case.stem + '-check', [check, 'check', case], 1, reason)
        run(case.stem + '-export', [native, 'export', case, 'bad', 'vive_bad'], 1, reason)
    pair_source = paired.read_text().replace('import raw-view.vive', import_source.strip())
    projections = [('first', 'first[0,0] second'), ('second', 'first second[0,0]'),
                   ('both', 'first[0,0] second[0,0]')]
    for side, actuals in projections:
        f = out / ('pair-' + side + '.vive')
        f.write_text(pair_source.replace('call text_pair first second pair', 'call text_pair ' + actuals + ' pair'))
        run(f.stem + '-check', [check, 'check', f], 1, crossed)
        run(f.stem + '-export', [native, 'export', f, 'right_first', 'vive_bad'], 1, crossed)
    run('host-escape', [native, 'export', paired, 'text_pair', 'vive_escape'], 1,
        'has no inline host layout')

    for profile, flags in [('optimized', ['-O3']), ('sanitized', ['-O1', '-g',
                            '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        objects = []
        for root, unit in units.items():
            obj = out / (root + '-' + profile + '.o')
            run(root + '-' + profile, [args.clang, '-std=c11', *flags, '-I', CORE/'runtime', '-c', unit, '-o', obj])
            objects.append(obj)
        exe = out / profile
        link = [item for obj in objects for item in ['-C', 'link-arg=' + str(obj)]]
        if profile == 'sanitized':
            link += ['-C', 'link-arg=-fsanitize=address,undefined']
        run(profile + '-link', [args.rustc, '--edition=2021', '-C', 'opt-level=2', '-C', 'panic=abort',
            '-C', 'linker=' + args.clang, HERE/'positions.rs', *link, '-o', exe])
        run(profile, [exe, out/(profile+'.tsv')])
    expected = (out/'optimized.tsv').read_bytes()
    if (out/'sanitized.tsv').read_bytes() != expected:
        raise ValueError('Rust controls differed between native profiles')
    print(run('reference', [args.lean, '--run', HERE/'PositionReference.lean', source, paired, out/'optimized.tsv']).strip())
    print(f'{len(expected.splitlines())} single plus 5 paired native calls per profile, {len(units)} roots, '
          f'{len(variants) + len(projections)} misuse cases rejected in both entry points, scoped host export refused')


if __name__ == '__main__':
    main()
