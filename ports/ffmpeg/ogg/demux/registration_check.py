"""Compare registered Ogg descriptors against the original FFmpeg objects."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.native_probe import recipe

PROBE = r'''
#include <stdio.h>
#include <string.h>
#define ff_ogg_demuxer reference_format
#define ogg_codecs reference_codecs
#include "oggdec.c"
#undef ff_ogg_demuxer
#undef ogg_codecs
#include "codecs.h"
#include "format.h"

int main(void)
{
    const AVInputFormat *a = &reference_format.p, *b = &ff_ogg_demuxer.p;
    if (sizeof(reference_codecs) != sizeof(ogg_codecs) ||
        memcmp(reference_codecs, ogg_codecs, sizeof(ogg_codecs)))
        return 1;
    if (strcmp(a->name, b->name) || strcmp(a->extensions, b->extensions) ||
        (a->long_name == NULL) != (b->long_name == NULL) ||
        (a->long_name && strcmp(a->long_name, b->long_name)) || a->flags != b->flags)
        return 2;
    if (reference_format.priv_data_size != ff_ogg_demuxer.priv_data_size ||
        reference_format.flags_internal != ff_ogg_demuxer.flags_internal ||
        reference_format.read_probe != ff_ogg_demuxer.read_probe ||
        reference_format.read_header != ff_ogg_demuxer.read_header ||
        reference_format.read_packet != ff_ogg_demuxer.read_packet ||
        reference_format.read_close != ff_ogg_demuxer.read_close ||
        reference_format.read_seek != ff_ogg_demuxer.read_seek ||
        reference_format.read_timestamp != ff_ogg_demuxer.read_timestamp)
        return 3;
    printf("%zu prioritized codecs and 6 callbacks, small=%d\n", FF_ARRAY_ELEMS(ogg_codecs)-1, CONFIG_SMALL);
    return 0;
}
'''


def check(build, include, work):
    original = (build / 'src').resolve()
    source = work / 'registry.c'
    source.write_text(PROBE)
    for small in (0, 1):
        (work / 'config.h').write_text((build / 'config.h').read_text() + f'\n#undef CONFIG_SMALL\n#define CONFIG_SMALL {small}\n')
        command = recipe(build, 'fftools/ffprobe.o', 'ffprobe_g')
        command = [arg for arg in command if not (arg.startswith('fftools/') and arg.endswith('.o'))]
        command[command.index('-o') + 1] = work / 'registry'
        command[1:1] = ['-DHAVE_AV_CONFIG_H', '-I', work, '-I', build, '-I', include, '-I', original / 'libavformat', '-I', original, source]
        subprocess.run(command, cwd=build, check=True)
        subprocess.run([work / 'registry'], check=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=Path)
    p.add_argument('headers', type=Path, help='generated ogg_demux include directory')
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(a.stock.resolve(), a.headers.resolve(), Path(tmp))
