"""Restore the input model, ratio writer, and subjects from each original slice study."""
from dataclasses import dataclass
from pathlib import Path
import runpy
import sys

from benchmarks.studies.core.owner_iterator_branches import products
from benchmarks.toolchain_sources import archive, issuer_lock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CHUNKS = 'core/bench/slice-chunks/traversal'
CARRIER = '37f3d1062857d961fb50ab01972c533a22771bcf'
POSITION_SOURCE = products.QuerySource(CARRIER, CHUNKS, 'b502f6846404dae7694e3be5fd300449f58221c9', HERE / 'position.cpp')
SKIP_SOURCE = products.QuerySource(products.ORIGINAL, products.TRAVERSAL, products.ISSUER, HERE / 'skip.cpp')


@dataclass(frozen=True)
class Panel:
    name: str
    source: products.QuerySource
    tape: str
    roles: dict
    default: tuple


POSITIONS = Panel('positions', POSITION_SOURCE, 'traversal', {'vive': 'original', 'rust': 'rust'},
                  ('traversal_word', 4096, 1, 'clock-first'))
ITERATORS = Panel('iterators', SKIP_SOURCE, 'iter', {'vive': 'original', 'rust': 'rust'},
                  ('iter_owner', 4096, 1, 'clock-first'))
OWNER_ORDER = Panel('owner-order', products.ITERATOR, 'strategies',
                    {'old': 'original', 'fast': 'candidate', 'rust': 'rust', 'cpp': 'cpp'},
                    ('iter_owner', 4096, 1, 'clock-first'))
SHIPPING = {name: name for name in ('before', 'after', 'rust', 'cpp')}


def operator(args, panel):
    base = args.cache / 'operators' / panel.name
    with issuer_lock(base):
        if not (base / 'ready').is_file():
            paths = [CHUNKS + '/measure.py', 'core/bench/owned-vector/paired_lifecycle.py',
                     'core/bench/btree-into/sample_clear.py', 'core/bench/algorithms/measure.py']
            if panel is not POSITIONS:
                paths.append(products.TRAVERSAL + '/measure.py')
            archive(args.repo, panel.source.revision, paths, base)
            if panel is OWNER_ORDER:
                archive(args.repo, products.REPORT, [products.TRAVERSAL + '/owner-order/compare.py'], base)
            (base / 'ready').touch()
    sys.path.insert(0, str(base / 'core'))
    module = runpy.run_path(str(base / panel.source.directory / 'measure.py'))
    if panel is OWNER_ORDER:
        writer = runpy.run_path(str(base / products.TRAVERSAL / 'owner-order/compare.py'))['ratios']
    else:
        writer = runpy.run_path(str(base / 'core/bench/owned-vector/paired_lifecycle.py'))['write_ratios']
    return module['expected'], writer
