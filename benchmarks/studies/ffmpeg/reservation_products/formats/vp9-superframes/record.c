// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <inttypes.h>
#include <stdio.h>
#include "libavcodec/packet.h"

static void record_packet(const AVPacket *p)
{
    printf("%d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d\n", p->size, p->flags,
           p->stream_index, p->pts, p->dts, p->duration, p->pos, p->side_data_elems);
    fwrite(p->data, 1, p->size, stdout);
    for (int i = 0; i < p->side_data_elems; ++i) {
        printf("%d %zu\n", p->side_data[i].type, p->side_data[i].size);
        fwrite(p->side_data[i].data, 1, p->side_data[i].size, stdout);
    }
}

#define VIVE_RECORD_PACKETS
#include "clock.c"
