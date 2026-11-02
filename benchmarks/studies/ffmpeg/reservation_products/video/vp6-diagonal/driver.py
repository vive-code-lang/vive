from pathlib import Path
import struct

from model import Job
from reservation_products.video.additional import output, packet_decodes
from reservation_products.video.build import build
from reservation_products.video.receiver import program, requested

HERE = Path(__file__).resolve().parent
BLOCKS = HERE.parents[4]/'cases/ports/ffmpeg/video/video_vp6_diagonal/blocks.bin'


def jobs(study, products, work):
    films = (('ea-second', 12), ('alpha', 12), ('flash', 12))
    rows = [
        *packet_decodes(study, products, work, films, 'registered', 'default-'),
        *packet_decodes(study, products, work, films, 'scalar', 'scalar-'),
    ]
    count, = struct.unpack_from('<I', BLOCKS.read_bytes(), 4)
    repeats = 128
    for dispatch in ('default', 'scalar'):
        name = 'dsp-'+dispatch
        if not requested(products, name):
            continue
        prefix = {arm: [program(study, products, arm, 'dsp'), dispatch, BLOCKS] for arm in study.manifest['arms']}
        def timer(path):
            blocks, cycles, wall, cpu, checksum = map(int, path.read_text().split())
            if (blocks, cycles) != (count, repeats):
                raise ValueError('The VP6DSP callback count changed')
            return {'operation_ns': wall, 'operation_cpu_ns': cpu, 'blocks': blocks*cycles, 'checksum': checksum}
        rows.append(Job(name, {arm: cmd+['bench', repeats] for arm, cmd in prefix.items()},
                        output, count*repeats, 'block', timer,
                        qualification={arm: cmd+['check', 1] for arm, cmd in prefix.items()}))
    return rows
