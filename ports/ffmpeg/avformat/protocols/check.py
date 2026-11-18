"""Compare the installed URL callbacks and ffmpeg byte streams with pinned stock."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def observer(target, output, libraries, cc, source_file=HERE / 'observe.c', *, cflags=()):
    config = dict(line.split('=', 1) for line in (target / 'ffbuild/config.mak').read_text().splitlines()
                  if '=' in line)
    source = target / config['SRC_PATH']
    names = ['avformat', 'avcodec', 'avutil']
    flags = [flag for name in names for flag in shlex.split(config.get('EXTRALIBS-' + name, ''))]
    subprocess.run([cc, '-std=c17', '-I', str(target), '-I', str(source), *cflags, str(source_file),
                    *(str(target / f'lib{name}/lib{name}.a') for name in names),
                    *(['-L' + str(libraries)] if libraries else []), *flags, '-o', str(output)], check=True)
    return output


def capture(command, **kw):
    p = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kw)
    return p.returncode, p.stdout, p.stderr


def verify_callbacks(build, callers):
    for unit, roots in callers.items():
        wanted = {'vive_' + name for name in roots}
        for mode in ('stock', 'vive'):
            output = subprocess.check_output(['nm', '-u', build / mode / 'libavformat' / (unit + '.o')], text=True)
            actual = wanted & {row.split()[-1].lstrip('_') for row in output.splitlines() if row.split()}
            required = wanted if mode == 'vive' else set()
            if actual != required and mode == 'vive':
                # A locally embedded procedure has no required linker import.
                # Qualify its actual compiler inputs and retained call before
                # allowing it to satisfy this observer's requested roots.
                sys.path.insert(0, str(HERE.parents[1]))
                from upstream.provider_delivery import installed_manifest
                if manifest := installed_manifest(build / mode, 'libavformat/' + unit):
                    from upstream.media_build import symbols
                    local = {}
                    caller = 'libavformat/' + unit
                    symbols(build / mode, mode, callers=[caller], manifest=manifest, local_evidence=local)
                    required = wanted - set(local.get(caller, {}).get('roots', ()))
            if actual != required:
                raise ValueError(f'{mode}/{unit}.o imports {sorted(actual)}, expected {sorted(required)}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('build', type=Path, help='contains stock/, vive/, link/')
    p.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = p.parse_args()
    build = args.build.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        stock, vive = [observer(build / name, tmp / name, build / 'link', args.cc) for name in ('stock', 'vive')]
        a, b, empty = (tmp / name for name in ('a', 'b', 'empty'))
        a.write_bytes(bytes(range(37)))
        b.write_bytes(b'two\xff')
        empty.touch()
        sparse = tmp / 'sparse'
        with sparse.open('wb') as f:
            f.truncate(2 ** 32 + 23)
        operations = ['r2', 'z', 's1', 'r3', 'e-1', 'r2', 'r1', 'c-2', 'r5']
        cases = []
        for uri in ['data:,plain%20text', 'data:,', 'data:text/plain,Hi', 'data:text/plain;base64,QUJDRA==',
                    'data:x/y;B,MTI', 'data:x/y;;;BAD;BasE,AAECAw', 'data:x/y;foo;BASE64x,abc',
                    'data:foo,broken', 'data:bad', 'data:;base64,broken', 'data:x/y;base64,QUJD!bad',
                    'data:x/y;base64,=ignored!']:
            cases.append([uri, 'r0', 'r1', 'r2', 'r20', 'r1'])
        cases.extend([[str(a), *operations], [f'file:{a}', 'opt:blocksize=2', 'r7', 'r7', 'a1', 'a2', 'a3'],
                      [str(a), 'opt:seekable=0', *operations], [str(a), 'opt:follow=1', 'e0', 'r1'],
                      [str(tmp / 'missing'), 'r1'], [f'subfile:{a}', *operations],
                      [f'subfile:{a}', 'opt:start=4', 'opt:end=11', *operations],
                      [f'subfile:{a}', 'opt:start=2', 'opt:end=100', 'e-1', 'r3', 's-3', 'c-8', 'r6'],
                      [f'subfile:{a}', 'opt:start=10', 'opt:end=4'],
                      [f'subfile:{sparse}', 'opt:start=2', 'z', 's2147483649', 's4294967301', 'c-3', 'r1'],
                      [f'concat:{a}||{empty}|{b}|', 'r35', 'r8', 'r1', *operations],
                      [f'concat:{b}|{tmp / "missing"}'], ['concat:'], [f'concat:|{a}']])
        listing = tmp / 'listing'
        listing.write_text(f'  {a}\r\n\n\t{empty}\n\'{b}\'\n')
        cases += [[f'concatf:{listing}', 'r35', 'r8', 'r1', *operations], [f'concatf:{empty}'], ['concatf:']]
        quoted = tmp / 'has space\nand newline '
        quoted.write_bytes(b'quoted')
        paths = tmp / 'quoted-list'
        paths.write_text(f"\n'{quoted}'   \r\n{b}\n")
        cases.append([f'concatf:{paths}', 'r4', 'r9', 'e-6', 'r9'])
        cases += [['pipe:4ab'], ['pipe:+'], ['fd:23'], ['pipe:999999999999999999999999'],
                  ['pipe:', 'opt:fd=999999'], ['fd:', 'opt:fd=999999']]
        directory = tmp / 'directory'
        directory.mkdir()
        (directory / 'regular').write_bytes(b'data')
        (directory / 'nested').mkdir()
        os.symlink('regular', directory / 'link')
        os.mkfifo(directory / 'fifo')
        cases += [['@dir', str(directory)], ['@dir', str(tmp / 'absent')]]
        for row in cases:
            left, right = [capture([exe, *row]) for exe in (stock, vive)]
            if left != right or left[0] != 0:
                raise AssertionError((row, left, right))
        for form in ('fd:', 'pipe:', 'pipe: +{}', 'pipe:000{}'):
            results = []
            for exe in (stock, vive):
                with a.open('rb') as f:
                    fd = f.fileno()
                    options = [f'opt:fd={fd}'] if '{}' not in form else []
                    rec = capture([exe, form.format(fd), *options, 'r3', 'r1', 'z'], pass_fds=(fd,))
                    results.append((rec, f.read(1)))
            assert results[0] == results[1] and b'read 3 000102' in results[0][0][1], (form, results)
        for uri in ['pipe:', 'fd:']:
            streams = [capture([exe, uri, 'r3', 'r1', 'r5', 'r1'], input=b'pipe') for exe in (stock, vive)]
            assert streams[0] == streams[1] and b'read 3 706970' in streams[0][1], (uri, streams)
        writes = []
        for exe in (stock, vive):
            out = tmp / 'output'
            out.write_bytes(b'previous')
            record = [capture([exe, str(out), 'opt:truncate=0', 'opt:blocksize=2', 'write', 'wABCD', 'wxy', 'e0'])]
            record.append(out.read_bytes())
            record.append(capture([exe, str(out), 'opt:pkt_size=123', 'write', 'wt']))
            other = out.with_suffix('.moved')
            record.append(capture([exe, '@move', f'file:{out}', f'file:{other}']))
            record.append(other.read_bytes())
            record.append(capture([exe, '@delete', f'file:{other}']))
            record.append(capture([exe, '@delete', f'file:{other}']))
            writes.append(record)
        assert writes[0] == writes[1] and writes[0][1] == b'ABxyious' and writes[0][4] == b't', writes
        for exe in (stock, vive):
            for text, expected in [('MTI', b'read 1 31\nread -'), ('MTI=', b'read 2 3132\nread -')]:
                rec = capture([exe, 'data:x/y;B,' + text, 'r9', 'r1'])
                assert expected in rec[1], rec
        cli = ['-v', 'error', '-f', 'data', '-i', 'data:application/octet-stream;base64,AAEC/yA=',
               '-map', '0', '-c', 'copy', '-f', 'data', 'pipe:1']
        for name in ('stock', 'vive'):
            status, out, err = capture([build / name / 'ffmpeg', *cli])
            assert (status, out, err) == (0, bytes([0, 1, 2, 255, 32]), b''), (status, out, err)
        print(f'{len(cases)} URL callback histories matched; both registered binaries copied the expected payload.')


if __name__ == '__main__':
    main()
