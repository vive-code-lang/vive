"""Compare generated table entries against both original decoder translation units."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def recipe(stock, target, source):
    flags = subprocess.check_output(['make', '-snW', str(source), 'V=1', target], cwd=stock, text=True)
    return next(shlex.split(line) for line in flags.splitlines() if ' -o ' + target + ' ' in line)


def check(stock, work, runtime, generated):
    work.mkdir(parents=True, exist_ok=True)
    src = (stock / 'src').resolve()
    source_root = next(line.split('=', 1)[1] for line in (stock / 'ffbuild/config.mak').read_text().splitlines()
                       if line.startswith('SRC_PATH='))
    objects = []
    for profile in ('fixed', 'float'):
        relative = Path(f'libavcodec/mpegaudiodec_{profile}.c')
        unit = work / f'oracle_{profile}.c'
        unit.write_text(f'#include "{src / relative}"\n'
                        f'void oracle_{profile}(uint32_t *, uint32_t *, uint32_t *);\n'
                        f'void oracle_{profile}(uint32_t *values, uint32_t *ones, uint32_t *intensity) {{\n'
                        '    decode_init_static();\n'
                        '    memcpy(values, RENAME(expval_table), sizeof(RENAME(expval_table)));\n'
                        '    memcpy(ones, RENAME(exp_table), sizeof(RENAME(exp_table)));\n'
                        '    memcpy(intensity, is_table_lsf, sizeof(is_table_lsf));\n}\n')
        target = str(relative.with_suffix('.o'))
        cmd = recipe(stock, target, Path(source_root) / relative)
        cc = cmd[0]
        obj = unit.with_suffix('.o')
        cmd[cmd.index('-o') + 1] = str(obj)
        cmd[cmd.index(next(x for x in cmd if x.endswith(str(relative))))] = str(unit)
        if '-MF' in cmd:
            cmd[cmd.index('-MF') + 1] = str(obj.with_suffix('.d'))
        subprocess.run(cmd, cwd=stock, check=True)
        objects.append(obj)
    common = Path('libavcodec/mpegaudiodec_common.c')
    unit = work / 'oracle_common.c'
    unit.write_text(f'#include "{src / common}"\n#include "{HERE / "common_check.h"}"\n')
    cmd = recipe(stock, str(common.with_suffix('.o')), Path(source_root) / common)
    cmd[cmd.index(next(x for x in cmd if x.endswith(str(common))))] = str(unit)
    obj = unit.with_suffix('.o')
    cmd[cmd.index('-o') + 1] = str(obj)
    if '-MF' in cmd:
        cmd[cmd.index('-MF') + 1] = str(obj.with_suffix('.d'))
    subprocess.run(cmd, cwd=stock, check=True)
    objects.append(obj)
    for name in ('small', 'escape', 'intensity', 'common'):
        unit = generated / f'vive_mpa_table_{name}.c'
        obj = work / unit.with_suffix('.o').name
        subprocess.run([cc, '-std=c11', '-O2', '-fno-fast-math', '-frounding-math', '-ffp-contract=off',
                        '-I', runtime, '-c', unit, '-o', obj], check=True)
        objects.append(obj)
    link = [x for x in recipe(stock, 'ffmpeg_g', 'libavcodec/libavcodec.a') if not x.startswith('fftools/')]
    exe = work / 'compare'
    link[link.index('-o') + 1] = str(exe)
    idx = link.index('-lavcodec') if '-lavcodec' in link else link.index('libavcodec/libavcodec.a')
    link[idx:idx] = [str(HERE / 'check.c'), *map(str, objects)]
    subprocess.run(link, cwd=stock, check=True)
    failed = False
    for mode, label in enumerate(('nearest', 'toward-zero', 'up', 'down')):
        print(label, flush=True)
        result = subprocess.run([exe, str(mode)])
        failed |= result.returncode != 0
    return int(failed)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    core = HERE.parents[3] / 'core'
    parser.add_argument('--stock', type=Path, required=True, help='the original FFmpeg build directory')
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--runtime', type=Path, default=core / 'runtime')
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument('--generated', type=Path, help='directory with previously exported table workers')
    sources.add_argument('--native', type=Path, help='Vive nativeC, defaulting to the repository build')
    args = parser.parse_args()
    work = args.work.resolve()
    generated = args.generated
    if generated is None:
        sys.path.insert(0, str(HERE.parents[3]))
        from ports.ffmpeg.mpaudio.tables.build import objects
        objects(work / 'provider', (args.native or core / '.lake/build/bin/nativeC').resolve(),
                core, 'cc', runtime=args.runtime.resolve())
        generated = work / 'provider/tables'
    raise SystemExit(check(args.stock.resolve(), work, args.runtime.resolve(), generated.resolve()))
