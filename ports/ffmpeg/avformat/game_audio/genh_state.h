/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <game_callbacks.h>

typedef struct GENHDemuxContext {
    unsigned packet_mode;
    unsigned stride;
} GENHDemuxContext;

bool ff_vive_genh_save(uint64_t ref, uint64_t mode, uint64_t stride)
{
    GENHDemuxContext *c = psx_input(ref)->format->priv_data;
    c->packet_mode = mode;
    c->stride = stride;
    return true;
}

bool ff_vive_genh_load(uint64_t ref, uint64_t *mode, uint64_t *stride)
{
    GENHDemuxContext *c = psx_input(ref)->format->priv_data;
    *mode = c->packet_mode;
    *stride = c->stride;
    return true;
}
