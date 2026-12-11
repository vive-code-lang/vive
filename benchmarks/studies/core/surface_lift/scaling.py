"""Measure compiler cost as procedures, records or control-flow graphs grow."""
import argparse
import gc
import json
import math
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))


HEADER = 'proc item_{i} in x:word out?:word ok = out err ='
CORE = '''  locals mixed:word
  xor mixed x 0x9e3779b9
  lt mixed 256 -> small large
small: set out mixed
  return ok
large: shr out mixed 4
  return ok'''
SURFACE = '''surface {
  mixed := x ^ 0x9e3779b9;
  if mixed < 256 { return mixed; }
  return mixed >> 4;
}'''


def fixture(directory, body, count, per_file):
    directory.mkdir(parents=True, exist_ok=True)
    units = {}
    for start in range(0, count, per_file):
        file = directory / f'unit{start}.vive'
        text = ''.join(HEADER.format(i=i) + '\n' + body + '\nend\n' for i in range(start, min(count, start + per_file)))
        file.write_text(text)
        units[str(file)] = text
    root = directory / 'app.vive'
    root.write_text(''.join(f'import {Path(p).name}\n' for p in units))
    return root, units


def measure(action):
    start = time.perf_counter_ns()
    action()
    return (time.perf_counter_ns() - start) / 1e6


def frontend_clock(file, rounds, compiler):
    clock = compiler.with_name('surfaceFrontendClock')
    report = json.loads(subprocess.check_output([clock, file, str(rounds)]))
    if not report['lines']:
        raise ValueError(f'no instructions lowered from {file}')
    return [ns / 1e6 for ns in report['samples_ns']]


def exponent(points):
    x, y = zip(*[(math.log(n), math.log(ms)) for n, ms in points])
    return statistics.covariance(x, y) / statistics.variance(x)


def time_bodies(area, texts, rounds, compiler, native):
    area.mkdir(parents=True, exist_ok=True)
    outputs = {}
    for arm,text in texts.items():
        file=area/(arm+'.vive');file.write_text(text)
        def invoke(argv):
            subprocess.run(argv,check=True,stdout=subprocess.DEVNULL)
        actions={'check':lambda:invoke([compiler,'check',file]),'native_export':lambda:invoke([native,'export',file,'roll','vive_entry'])}
        outputs[arm]={}
        for mode,action in actions.items():
            action()
            outputs[arm][mode]=[measure(action) for _ in range(rounds)]
        outputs[arm]['frontend'] = frontend_clock(file, rounds, compiler)
    return outputs


def growing_body(area, n, rounds, compiler, native):
    header='proc roll in x:word y:word result?:word ok = result err =\n'
    texts={
        'core':header+'  locals value:word\n  set value x\n'+
            ''.join(f'  xor value value {17*i+1}\n' for i in range(n))+'  xor result value y\n  return ok\nend\n',
        'surface':header+'surface {\n  value := x;\n'+
            ''.join(f'  value = value ^ {17*i+1};\n' for i in range(n))+'  return value ^ y;\n}\nend\n'}
    return dict(operations=n, **time_bodies(area, texts, rounds, compiler, native))


def records(area, width, rounds, compiler, native):
    # Both declarations give the worker the same layout. Vary only the
    # size of the schema it projects and whether it substitutes T.
    fields = ' '.join(f'f{i}' for i in range(width))
    texts = {}
    for kind, record, field, instance in [('plain', 'Row', 'u32', 'Row'),
                                          ('generic', 'Row<T>', 'T', 'Row<u32>')]:
        texts[kind] = f"""record {record} repr C
  {fields}:{field}
  derive copy forget

fn roll(row:ref<{instance}>) -> n:word
  total := 0
  static for member in Row
    total += word(row.member)
  return total
"""
    return dict(fields=width, **time_bodies(area, texts, rounds, compiler, native))


def check(compiler, file, count):
    result = subprocess.check_output([compiler, 'check', file], text=True)
    if result.strip() != f'checked {count} procedures':
        raise ValueError(result)


def joins(area, shape, n, rounds, compiler):
    # Each procedure XORs the integers from 1 through min(key, n).
    lines = ['proc fold in key:word total?:word ok = total err =']
    locals_count = {'diamonds': n, 'ladder': 0, 'dispatch': n + 1, 'guards': n}[shape]
    if locals_count:
        lines.append('  locals ' + ' '.join(f'x{i}:word' for i in range(locals_count)))
    lines.append('  set total 0')
    if shape == 'diamonds':
        for i in range(n):
            lines += [f'  lt {i} key else next{i}',
                      f'  set x{i} {i+1}', f'  xor total total x{i}', f'next{i}:']
    elif shape == 'guards':
        lines.extend(f'  set x{i} {i+1}' for i in range(n))
        for i in range(n):
            lines += [f'  lt {i} key else done', f'  xor total total x{i}']
        lines.append('done:')
    elif shape == 'dispatch':
        lines += ['  set x0 0', 'loop:', '  lt x0 key else done']
        for i in range(1, n + 1):
            lines += [f'  eq x0 {i-1} else next{i}', f'  set x{i} {i}',
                      f'  xor total total x{i}', '  jump advance', f'next{i}:']
        lines += ['  jump done', 'advance:', '  add x0 x0 1', '  jump loop', 'done:']
    else:
        suffixes = range(n, 0, -1)
        lines += [f'  lt key {i} else tail{i}' for i in suffixes]
        lines.append('  jump done')
        lines += [f'tail{i}: xor total total {i}' for i in suffixes]
        lines.append('done:')
    area.mkdir(parents=True, exist_ok=True)
    file = area / (shape + '.vive')
    file.write_text('\n'.join(lines + ['  return ok', 'end', '']))
    action = lambda: check(compiler, file, 1)
    action()
    return dict(shape=shape, branches=n, slots=2 + locals_count,
                check=[measure(action) for _ in range(rounds)])


def joined_lenders(width, reverse):
    args = ' '.join(f'a{i}:ref<Box>' for i in range(width))
    rows = ['record Box value:word',
            f'proc choose in side:word {args} result?:word ok = result err =',
            '  locals selected:ref<word>']
    indices = range(width)
    for i in reversed(indices) if reverse else indices:
        rows += [f'  eq side {i} else next{i}', f'  ref.field selected a{i} value',
                 '  jump read', f'next{i}:']
    rows += ['  return err', 'read:', '  ref.word result selected', '  drop selected',
             '  return ok', 'end']
    return '\n'.join(rows) + '\n'


def loan_sources(width, shape):
    if shape == 'joined':
        return width + 1, width, {'forward': joined_lenders(width, False),
                                  'reverse': joined_lenders(width, True)}
    words = [f'x{i}:word' for i in range(width - 1)]
    records = 'record Box item:word\n'
    if shape == 'nested':
        records += 'record Shelf box:Box\nrecord Store shelf:Shelf\n'
        lender, source = 'view:ref<Store>', 'box'
        setup = ('  locals x:word shelf:ref<Shelf> box:ref<Box>\n'
                 '  ref.field shelf view shelf\n  ref.field box shelf box\n')
    else:
        lender, source = 'view:ref<Box>', 'view'
        setup = '  locals x:word\n'
    projection = f'  ref.field held {source} item\n'
    read = projection + '  ref.word x held\n  xor total total x\n  drop held\n'
    if shape == 'guarded':
        setup = ''.join(f'  lt 0 x{i} ?\n' for i in range(width - 1))
        repeats = 0
    else:
        repeats = width
    body = setup + '  set total 0\n' + read * repeats + projection + '  return ok\nend\n'
    sources = {}
    for position, args in [('first', [lender, *words]), ('last', [*words, lender])]:
        header = f"proc fold in {' '.join(args)} held?:ref<word>@view total?:word ok = held total err =\n"
        sources[position] = records + header + body
    return width, repeats + 1, sources


def paired_checks(area, rounds, compiler, sources, prefix, count):
    area.mkdir(parents=True, exist_ok=True)
    files = {}
    for kind, text in sources.items():
        path = area / f'{prefix}-{kind}.vive'
        path.write_text(text)
        check(compiler, path, count)
        files[kind] = path
    times = {kind: [] for kind in files}
    for i in range(rounds):
        for kind in reversed(files) if i % 2 else files:
            times[kind].append(measure(lambda: check(compiler, files[kind], count)))
    return times


def loans(area, width, rounds, compiler, shape):
    inputs, projections, sources = loan_sources(width, shape)
    times = paired_checks(area, rounds, compiler, sources, 'loan', 1)
    return dict(shape=shape, inputs=inputs, projections=projections, check=times)


def field_calls(area, width, rounds, compiler):
    fields = ' '.join(f'f{i}' for i in range(width))
    inputs = ' '.join(f'x{i}:word' for i in range(width))
    callee = f"""proc sum_ends in {inputs} out?:word ok = out err =
  add out x0 x{width-1}
  return ok
end
"""
    siblings = ' '.join(f'row.f{i}' for i in range(width))
    roots = ' '.join(f'x{i}' for i in range(width))
    sources = {
        'siblings': f"""record Row {fields}:word
{callee}proc caller in row:Row out?:word ok = out err =
  call sum_ends {siblings} out ?
  return ok
end
""",
        'roots': f"""record Pair first second:word
{callee}proc caller in pair:Pair {inputs} out?:word ok = out err =
  add pair.first pair.first 1
  call sum_ends {roots} out ?
  return ok
end
"""}
    return dict(inputs=width, check=paired_checks(area, rounds, compiler, sources, 'call', 2))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work', required=True, type=Path)
    p.add_argument('--output', required=True, type=Path)
    p.add_argument('--sizes', nargs='+', type=int)
    p.add_argument('--compiler', type=Path, default=ROOT/'core/.lake/build/bin/vive')
    p.add_argument('--rounds', type=int, default=5)
    cases = p.add_mutually_exclusive_group()
    cases.add_argument('--records', choices=['read', 'call'], nargs='?', const='read',
                       help='visit each field or pass all fields in a single call')
    cases.add_argument('--body-only',action='store_true',help='vary operations inside one procedure')
    cases.add_argument('--flow', choices=['diamonds', 'ladder', 'dispatch', 'guards'],
                       help='check a procedure with many branch joins')
    cases.add_argument('--loans', choices=['direct', 'nested', 'guarded', 'joined'], nargs='?', const='direct',
                       help='compare lender positions or the order of branches that share a result')
    a = p.parse_args()
    compiler = a.compiler.resolve()
    native = compiler.with_name('nativeC')
    if a.flow:
        sizes = a.sizes or ([64, 128, 256] if a.flow != 'ladder' else [256, 512, 1024])
        rows = [joins(a.work/str(n), a.flow, n, a.rounds, compiler) for n in sizes]
        a.output.write_text(json.dumps(dict(host=platform.platform(), rows=rows), indent=2)+'\n')
        return
    a.sizes = a.sizes or [16, 32, 64, 128, 256, 512, 1024]
    if a.records or a.loans:
        if a.loans:
            rows = [loans(a.work/str(n), n, a.rounds, compiler, a.loans) for n in a.sizes]
        elif a.records == 'call':
            rows = [field_calls(a.work/str(n), n, a.rounds, compiler) for n in a.sizes]
        else:
            rows = [records(a.work/str(n), n, a.rounds, compiler, native) for n in a.sizes]
        a.output.write_text(json.dumps(dict(host=platform.platform(), rows=rows), indent=2)+'\n')
        return
    if a.body_only:
        rows=[growing_body(a.work/str(n),n,a.rounds,compiler,native) for n in (8,16,32,64,128,192)]
        slopes={m:exponent([(r['operations'],statistics.median(r['surface'][m])) for r in rows[-4:]])
                for m in rows[0]['surface']}
        a.output.write_text(json.dumps(dict(host=platform.platform(),rows=rows,exponents=slopes),indent=2)+'\n')
        return
    rows = []
    for files in ('single', 'imported'):
        for n in a.sizes:
            row = dict(layout=files, procedures=n)
            for arm, body in [('core', CORE), ('surface', SURFACE)]:
                root, units = fixture(a.work/files/str(n)/arm, body, n, n if files=='single' else 4)
                row['files'] = len(units)
                def export():
                    subprocess.run([native, 'export', root, 'item_0', 'vive_entry'], stdout=subprocess.DEVNULL, check=True)
                actions = {'check': lambda: check(compiler, root, n), 'native_export': export}
                trials = {}
                for key, action in actions.items():
                    action()  # Separate filesystem and import warmup from recorded trials.
                    trials[key] = []
                    for _ in range(a.rounds):
                        gc.collect()
                        trials[key].append(measure(action))
                trials['frontend'] = frontend_clock(root, a.rounds, compiler)
                row[arm] = trials
            rows.append(row)
            print(files, n, {arm:{key:round(statistics.median(v),2) for key,v in row[arm].items()} for arm in ('core','surface')},flush=True)
            a.output.write_text(json.dumps(dict(host=platform.platform(),rows=rows),indent=2)+'\n')
    slopes = {}
    for layout in ('single','imported'):
        by_size = [r for r in rows if r['layout']==layout]
        slopes[layout] = {key:exponent([(r['procedures'],statistics.median(r[arm][mode])) for r in by_size[-4:]])
                          for arm in ('core','surface') for mode in by_size[0][arm] for key in [arm+'_'+mode]}
    a.output.write_text(json.dumps(dict(host=platform.platform(),rows=rows,exponents=slopes),indent=2)+'\n')


if __name__ == '__main__':
    main()
