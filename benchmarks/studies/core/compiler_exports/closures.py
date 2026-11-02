"""Count concrete checked procedure bodies revisited across exported roots."""
from collections import Counter
import os
from pathlib import Path
import subprocess

from benchmarks.build import lake_for


def report(lines):
    visits = [line.split('\t') for line in lines]
    bodies = Counter(body for _, _, body in visits)
    names = {body: name for _, name, body in visits}
    return dict(roots=len({root for root, _, _ in visits}), procedure_visits=len(visits),
                distinct_checked_bodies=len(bodies), repeated_visits=len(visits) - len(bodies),
                bodies=[dict(name=names[body], id=int(body), visits=count) for body, count in bodies.most_common()],
                per_root=dict(Counter(root for root, _, _ in visits)))


def census(core, source, roots, output, lake=None):
    executable = Path(lake_for(core, lake)).resolve()
    env = dict(os.environ, PATH=str(executable.parent) + ':' + os.environ['PATH'],
               VIVE_STDLIB=str(core / 'std'), LEAN_NUM_THREADS='1')
    with output.open('w') as stream:
        subprocess.run([executable, 'env', 'lean', '--run', Path(__file__).with_name('closure_overlap.lean'),
                        source, *roots], cwd=core, env=env, stdout=stream, check=True)
    return report(output.read_text().splitlines())
