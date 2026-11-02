"""Count instructions inside FFmpeg's registered audio framer on ordinary frames."""
import argparse
import json
import shutil
import subprocess
from pathlib import Path


CASES = [
    (1, 1, 0, 'u8', 2, 5, 2),
    (4, 0, 0, 's16', 2, 6, 3),
    (4, 1, 0, 's16', 2, 6, 3),
    (8, 1, 0, 'fltp', 2, 8, 8),
    (17, 1, 0, 's16p', 10, 5, 5),
    (31, 0, 0, 's16p', 10, 5, 1),
    (31, 1, 0, 's16p', 10, 5, 1),
    (17, 1, 1, 'u8p', 2, 7, 3),
]


def outputs(wire):
    return [line for line in wire.splitlines() if line.startswith((b'config ', b'feed ', b'activate ', b'output ', b'after', b'input-held ', b'output-held ', b'end'))]


def run(issuer, registered, out):
    cfg = issuer / 'builtin/stock'
    command = json.loads((issuer / 'program-link-recipes.json').read_text())['links']['stock']['ffprobe'][0]
    reports = {}
    baselines = {}
    for role in ('stock', 'checked'):
        source, dest = registered / role, out / role
        dest.mkdir(parents=True)
        member = dest / 'af_asetnsamples.o'
        subprocess.run(['objcopy', '--redefine-sym', 'activate=observed_asetnsamples_activate', source / member.name, member], check=True)
        library = dest / 'libavfilter.a'
        shutil.copyfile(source / library.name, library)
        subprocess.run(['ar', 'rcs', library, member], check=True)
        argv = [s for s in command if not (s.startswith('fftools/') and s.endswith('.o'))]
        argv[1:1] = [str(source / 'actor.o')]
        argv[argv.index('ffprobe_g')] = str(dest / 'actor')
        pos = argv.index('-lavfilter')
        argv[pos:pos+1] = [str(library)] + ([str(source / 'provider/libvive_asetnsamples.a')] if role == 'checked' else [])
        subprocess.run(argv, cwd=cfg, check=True)
        records = []
        for i, case in enumerate(CASES):
            args = [*map(str, case), 'none', 'none', '-1']
            previous = subprocess.run([source / 'actor', *args], capture_output=True, check=True)
            program = [dest / 'actor', *args]
            plain = subprocess.run(program, capture_output=True, check=True)
            assert outputs(plain.stdout) == outputs(previous.stdout), (role, case)
            if role == 'stock':
                baselines[i] = plain.stdout
            else:
                assert plain.stdout == baselines[i], case
            trace = dest / f'{i}.callgrind'
            command_line = ['valgrind', '--tool=callgrind', '--collect-atstart=no',
                            '--toggle-collect=observed_asetnsamples_activate', '--callgrind-out-file=' + str(trace)]
            measured = subprocess.run([*command_line, *program], capture_output=True, check=True, timeout=120)
            assert measured.stdout == plain.stdout, (role, case)
            instructions, = [int(line.split()[1]) for line in trace.read_text().splitlines() if line.startswith('totals:')]
            assert instructions > 0
            records.append(dict(case=case, activations=sum(s.startswith(b'activate ') for s in outputs(plain.stdout)), guest_instructions=instructions))
        reports[role] = records
        (out / 'result.json').write_text(json.dumps(reports, indent=2) + '\n')
        print(issuer.name, role, [r['guest_instructions'] for r in records], flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('issuer', 'registered', 'out'):
        parser.add_argument(name, type=Path)
    run(**vars(parser.parse_args()))
