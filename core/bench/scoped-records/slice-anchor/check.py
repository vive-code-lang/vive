"""Check exact slice identity, both returns, re-opening and native code generation."""
import argparse
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
TOOLS = CORE / '.lake/build/bin'
MAX = (1 << 64) - 1


def run(args, **kw):
    return subprocess.run(list(map(str, args)), text=True, capture_output=True, **kw)


def accepted(args, **kw):
    process = run(args, **kw)
    assert process.returncode == 0, (args, process.stderr)
    return process.stdout


def misuse_cases(tmp):
    lib = (HERE / 'windows.vive').read_text()
    source = (HERE / 'probe.vive').read_text()
    next_call = 'call window_next<word> view moved item'
    mutations = [
        ('identical-sibling', source.replace(next_call, next_call.replace('view', 'sibling')), 'different view'),
        ('backing-parent', source.replace(next_call, next_call.replace('view', 'parent')), 'different view'),
        ('joined-origin', source.replace('view pos item else bad_pos', 'left pos item else bad_pos'), 'different view'),
        ('move-to-sibling', source.replace('moved:WindowCursor<word>@view', 'moved:WindowCursor<word>@sibling'), 'different view'),
        ('drop-live-view', source.replace('  move pos moved', '  drop view\n  move pos moved'), 'has a live read'),
        ('replace-live-view', source.replace('  move pos moved', '  slice.open view parent 0 0 else bad_sibling\n  move pos moved'), 'has a live read'),
        ('use-after-drop', source.replace('  move pos moved', '  drop pos\n  move pos moved'), 'is not definitely live'),
        ('private-forgery', source.replace('  move pos moved', '  unpack pos x\n  pack pos x\n  move pos moved'), 'private'),
    ]
    # A call with a vacant returned slice cannot use the cursor's live view as its result.
    sub = """
private proc subslice<T> in src:slice<T> child?:slice<T>@src ok = child err =
  slice.open child src 0 0 ?
  return ok
end
"""
    mutations.append(('call-rebind', source.replace('  move pos moved',
        '  call subslice<word> parent view else bad_sibling\n  move pos moved') + sub, "'view' must be vacant"))
    for name, code, reason in mutations:
        (tmp / 'windows.vive').write_text(lib)
        path = tmp / (name + '.vive')
        path.write_text(code)
        p = run([TOOLS / 'vive', 'check', path])
        assert p.returncode == 1 and reason in p.stderr, (name, reason, p.stderr)
    declarations = [
        ('borrowed-field', 'private record Bad<T> field:slice<T>', 'borrowed slice cannot be stored'),
        ('borrowed-element', 'private record Bad<T> items:buffer<slice<T>>', 'borrowed slice cannot be stored'),
        ('borrowed-anchor-element', 'private record Bad<T> anchored slice<ref<T>> offset:word', 'borrowed reference cannot be stored'),
        ('stored-position', 'private record Bad<T> item:WindowCursor<T>', 'cannot be stored'),
        ('borrowed-parameter-rebind', """proc rebind in view:slice<word> ok = err =
  slice.open view view 0 0 ?
  return ok
end""", 'borrowed parameter cannot be rebound'),
        ('repeated-paired-field', 'private record Bad<T> paired left left left:WindowCursor<T> right:WindowCursor<T>', 'paired record requires'),
    ]
    for name, declaration, reason in declarations:
        path = tmp / (name + '.vive')
        path.write_text(lib + '\n' + declaration + '\n')
        p = run([TOOLS / 'vive', 'check', path])
        assert p.returncode == 1 and reason in p.stderr, (name, reason, p.stderr)
    entry = tmp / 'host.vive'
    entry.write_text('import windows.vive\nproc boundary in view:slice<word> pos?:WindowCursor<word>@view ok = pos err =\n'
                     '  locals start:word\n  set start 0\n  call window_begin<word> view start pos ?\n  return ok\nend\n')
    accepted([TOOLS / 'vive', 'check', entry])
    refused = run([TOOLS / 'nativeC', 'export', entry, 'boundary', 'vive_boundary'])
    assert refused.returncode == 1 and not refused.stdout and 'concrete scalar results and scalar or borrowed inputs' in refused.stderr, refused.stderr
    return len(mutations) + len(declarations) + 1



def file_cases(tmp, cc, flags):
    library = HERE / 'file/file.vive'
    client = HERE / 'file/client.vive'
    entry = [TOOLS / 'nativeC', 'export', client, 'file_case', 'vive_file_case', '--trust-foreign-module']
    wrong = run([*entry, client])
    assert wrong.returncode == 1 and not wrong.stdout and 'requires host trust' in wrong.stderr
    (tmp / 'checked.inc').write_text(accepted([*entry, library]))
    exe = tmp / 'file-host'
    accepted([cc, '-std=c11', *flags, '-I', CORE / 'runtime', '-I', tmp, HERE / 'file/host.c', '-o', exe])
    trace = accepted([exe]).splitlines()
    assert len(trace) == 8  # Each row checks the actual descriptor and its final kernel state.

    src = client.read_text()
    (tmp / 'file.vive').write_text(library.read_text())
    for name, statement in [('drop', 'drop pos\n  jump done'), ('fault', 'fault')]:
        bad = tmp / (name + '-live-file.vive')
        bad.write_text(src.replace('call end_file view pos refused -> done pending', statement))
        result = run([TOOLS / 'vive', 'check', bad])
        assert result.returncode == 1 and "'ReadPosition' has no implicit disposer" in result.stderr, result.stderr
    return trace

def main(args):
    source = HERE / 'probe.vive'
    accepted([TOOLS / 'vive', 'check', source])
    nominals = json.loads(accepted([TOOLS / 'declarations', source]))['nominals']
    position = next(n for n in nominals if n['name'] == 'WindowCursor')
    assert position['anchorView'] == {'kind': 'slice', 'element': {'kind': 'parameter', 'name': 'T'}}
    assert not position['constructible'] and not position['fields']
    old = HERE.parent / 'host-boundary.vive'
    old_nominals = json.loads(accepted([TOOLS / 'declarations', old]))['nominals']
    old_position = next(n for n in old_nominals if n['name'] == 'HostPosition')
    assert old_position['anchorView'] == {'kind': 'ref', 'element': old_position['anchor']}

    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        rejected = misuse_cases(tmp)
        words = (0, 1, 2, 3, 4, 5, MAX)
        cases = list(itertools.product(words, repeat=3))
        expected = []
        for start, count, index in cases:
            ok = start <= 4 and count <= 4 - start and index < count
            expected.append(10 + start + index if ok else None)
        lines = [str(v) if v is not None else 'err' for v in expected]
        data = ''.join(f'{a} {b} {c}\n' for a, b, c in cases)
        host_module = CORE / '.lake/build/lib/lean/Vive/Core/Reference/Host.olean'
        if shutil.which('lake') and host_module.is_file():
            reference = accepted(['lake', 'env', 'lean', '--run', HERE / 'Reference.lean', source],
                                 cwd=CORE, input=data).splitlines()
            assert reference == lines
            probes = [([0, 1, 0], 10), ([0, 4, 4], None)]
        else:
            probes = zip(cases, expected)
        entries = [('probe', values, value) for values, value in probes]
        entries += [('branch', [0], 12), ('branch', [1], 21), ('branch', [MAX], 21), ('reopen', [], 71)]
        for entry, values, value in entries:
            result = json.loads(accepted([TOOLS / 'nativeC', 'reference', source, entry, *values]))
            assert result == {'status': 'ok' if value is not None else 'err', 'result': value}, (entry, values, result)
        header = accepted([TOOLS / 'nativeC', 'export-local', source, 'probe', 'vive_probe',
                           'branch', 'vive_branch', 'reopen', 'vive_reopen'])
        (tmp / 'checked.h').write_text(header)
        exe = tmp / 'check'
        flags = (['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-no-pie']
                 if args.sanitize else ['-O3'])
        accepted([args.cc, '-std=c11', *flags, '-I', CORE / 'runtime', '-I', tmp, HERE / 'host.c', '-o', exe])
        output = accepted([exe], input=data).splitlines()
        assert output == lines
        file_trace = file_cases(tmp, args.cc, flags)
    print(f'{len(cases)} slice geometries, 4 branch/reopen histories in Reference and native, {rejected} source/export refusals, {len(file_trace)} real-file paths and 3 rejected file operations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--sanitize', action='store_true')
    main(parser.parse_args())
