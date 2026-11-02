"""Use the original hash-clear region driver and the maintained three-arm clock."""
import filecmp
from itertools import product
import json
import os
from pathlib import Path
import shutil
import sys

here = Path(__file__).resolve().parent
core = here.parent / 'hash-clear-cpp/core'
sys.path[:0] = [str(core / 'bench/hash-storage'), str(core / 'bench/owned-vector'), str(core)]
from measure import model
from sample_clear import measure

out = here / sys.argv[1]
out.mkdir()
owners = Path('/tmp/xatu-region-d489-mapped-products')
sites = {}
for kind, layout, arm in product(('map_word', 'set_word'), ('clock-first', 'kernel-first'), ('vive', 'rust', 'cpp')):
    src = here / f'{kind}-clang-{layout}' if arm == 'cpp' else owners / f'{kind}-{arm}-{layout}'
    dst = out / f'{kind}-{arm}-{layout}'
    shutil.copy2(src, dst)
    assert filecmp.cmp(src, dst, shallow=False)
    sites[dst.name] = str(src)
(out / 'subjects.json').write_text(json.dumps(sites, indent=2) + '\n')
(out / 'intervals').mkdir()
os.environ['VIVE_CLEAR_INTERVALS'] = str(out / 'intervals')
cases = list(product(('map_word', 'set_word'), (65536,), (1, 3), ('clock-first', 'kernel-first')))
measure(out, int(sys.argv[2]), cases, lambda kind, n, mode: model(n, mode)[0], 175,
        modes=dict.fromkeys(('vive', 'rust', 'cpp'), 0), seed=809327, name='lifetime', per_arm_time=True)
