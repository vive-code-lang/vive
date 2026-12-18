"""Compare the same client and channel provider with nominal protocol phases and erased aliases."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('work', type=Path)
    p.add_argument('--cohort', type=Path, required=True, help='other unchanged exports from check.py')
    p.add_argument('--clang', default='/usr/bin/clang-18')
    p.add_argument('--bin', type=Path, default=CORE / '.lake/build/bin')
    args = p.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    original = (HERE / 'session.vive').read_text()
    token = 'std.buffer_session'
    assert original.count(token) == 1
    samples, commands = [], []

    def run(cmd, cwd):
        argv = list(map(str, cmd))
        with subprocess.Popen(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            out, err = child.communicate(timeout=60)
            commands.append([child.pid, child.returncode, str(cwd), argv])
        (args.work / 'commands.json').write_text(json.dumps(commands, indent=2) + '\n')
        if child.returncode:
            raise RuntimeError((cmd, err[-1200:]))
        return out

    main_src = args.work / 'main.c'
    main_src.write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stdlib.h>\n'
        'bool vive_protocol(uint64_t, uint64_t, uint64_t *, uint64_t *);\n'
        'int main(int argc, char **argv) { uint64_t x, y; if (argc != 3) return 2; '
        'uint64_t a = strtoull(argv[1], 0, 10), b = strtoull(argv[2], 0, 10); '
        'return !(vive_protocol(a, b, &x, &y) && x == a && y == b); }\n')
    for flavor, lib in [('typed', CORE / 'std/buffer_session.vive'), ('erased', HERE / 'erased_session.vive')]:
        arm = args.work / flavor
        arm.mkdir(exist_ok=True)
        body = original.replace(token, f'"{os.path.relpath(lib, arm)}"')
        if flavor == 'erased':
            body = re.sub(r'\b(SessionSender|SessionReceiver|SessionMessage)<[^<>]+>', r'\1', body)
        (arm / 'client.vive').write_text(body)
        unit = run([args.bin / 'nativeC', 'export', 'client.vive', 'protocol', 'vive_protocol',
                    '--trust-foreign-module', CORE / 'std/owned_channel.vive'], arm)
        (arm / 'generated.c').write_bytes(unit)
        if flavor == 'erased':
            # The exact misuse rejected by admission.py becomes type-correct when the phases are erased.
            (arm / 'early.vive').write_text(body.replace('session_abort_sender<Wire> tx else abort_first',
                                                         'session_finish_sender tx else abort_first'))
            run([args.bin / 'vive', 'check', 'early.vive'], arm)
        for opt in ('O3', 'Oz'):
            flags = ['-' + opt, '-std=c11', '-ffunction-sections', '-fdata-sections', '-pthread', '-I', CORE / 'runtime']
            obj, exe = opt + '.o', opt + '.exe'
            run([args.clang, *flags, '-c', 'generated.c', '-o', obj], arm)
            run([args.clang, *flags, obj, CORE / 'runtime/owned_channel.c', main_src, '-Wl,--gc-sections,-s', '-o', exe], arm)
            for a, b in [(0, 713), (713, 0), (2**64-1, 9)]:
                run([arm / exe, a, b], arm)
            for filename in [obj, exe]:
                sections = run(['size', '-A', filename], arm).decode()
                (arm / (filename + '.sections')).write_text(sections)
                text_size = sum(int(line.split()[1]) for line in sections.splitlines() if line.startswith('.text'))
                samples.append([flavor, opt, filename, text_size, (arm / filename).stat().st_size])
            (arm / (obj + '.nm')).write_bytes(run(['nm', '-S', '--size-sort', obj], arm))
        units = [args.cohort / (root + '.c') for root in ('probe', 'receiver_gone', 'exchange', 'burst', 'outcomes', 'nested', 'spawn_empty', 'spawn_twice')]
        cmd = [args.clang, '-std=c11', '-O3', '-pthread', '-I', CORE / 'runtime', '-include', HERE / 'audit.h',
               *units, 'generated.c', CORE / 'runtime/owned_channel.c', HERE / 'host.c',
               *['-Wl,--wrap=' + w for w in ('vv_owned_channel_send', 'vv_owned_channel_receive', 'pthread_create', 'pthread_join')],
               '-o', 'audit']
        run(cmd, arm)
        (arm / 'audit.out').write_bytes(run([arm / 'audit'], arm))
    table = 'library\topt\tproduct\ttext_bytes\tfile_bytes\n' + ''.join('\t'.join(map(str, s)) + '\n' for s in samples)
    (args.work / 'footprint.tsv').write_text(table)
    print(table, end='')


if __name__ == '__main__':
    main()
