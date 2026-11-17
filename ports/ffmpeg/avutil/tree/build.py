"""Build checked AVL traversal and balancing for the public AVTree API."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('av_tree_find_value', 'av_tree_change', 'av_tree_walk', 'av_tree_free')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    source = HERE / 'tree.vive'
    return archive_exports(out, native, runtime, cc, 'vive_avtree.h', 'libvive_avtree.a',
                           [(source, ROOTS + ('av_tree_rotation',), (source,))])
