"""Read actual events accumulated inside a marked Valgrind region."""
import subprocess


def event_totals(lines):
    labels = next(line.split()[1:] for line in lines if line.startswith('events:'))
    values = next(line.split()[1:] for line in lines if line.startswith('totals:'))
    return dict(zip(labels, map(int, values)))


def marked_instructions(argv, profile, *, stdin=None, env=None):
    command = ['valgrind', '--quiet', '--tool=callgrind', '--instr-atstart=no', '--cache-sim=no',
               '--branch-sim=no', '--callgrind-out-file=' + str(profile), *map(str, argv)]
    result = subprocess.run(command, input=stdin, text=True, capture_output=True, env=env)
    if result.returncode:
        raise RuntimeError(f"{' '.join(command)}\n{result.stderr or result.stdout}")
    return result.stdout, event_totals(profile.read_text().splitlines())['Ir']
