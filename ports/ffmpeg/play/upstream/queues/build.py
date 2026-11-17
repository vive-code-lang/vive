"""Build FFplay packet FIFO and decoded-frame queue workers."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE=Path(__file__).resolve().parent
PROCS=(
    'ffplay_pq_init',
    'ffplay_pq_put',
    'ffplay_pq_put_null',
    'ffplay_pq_flush',
    'ffplay_pq_destroy',
    'ffplay_pq_abort',
    'ffplay_pq_start',
    'ffplay_pq_get',
    'ffplay_fq_init',
    'ffplay_fq_destroy',
    'ffplay_fq_signal',
    'ffplay_fq_peek',
    'ffplay_fq_last',
    'ffplay_fq_available',
    'ffplay_fq_wait',
    'ffplay_fq_push',
    'ffplay_fq_next',
    'ffplay_fq_last_pos',
)

def library(link, compiler, cc, runtime):
    link.mkdir(parents=True,exist_ok=True)
    source=HERE/'queues.vive'
    header='vive_ffplay_queues.h'
    shutil.copyfile(HERE/header,link/header)
    shutil.copyfile(HERE/'bridge.h',link/'ffplay_queue_bridge.h')
    return archive_exports(link,compiler,runtime,cc,header,'libvive_ffplay_queues.a',
                           [(source,PROCS,(source,))])
