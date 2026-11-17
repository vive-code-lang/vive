/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mkv_stereo.h>

typedef struct FFMkvStereoRead {
    uint64_t type, invert, width, height, tag;
} FFMkvStereoRead;

static FFMkvStereoRead mkv_stereo_layout(uint64_t mode)
{
    FFMkvStereoRead r;
    vive_mkv_read_stereo(mode, &r.type, &r.invert, &r.width, &r.height, &r.tag);
    return r;
}

bool ff_vive_mkst_alloc(uint64_t type, uint64_t invert, uint64_t *raw, uint64_t *bytes)
{
    size_t size;
    AVStereo3D *s = av_stereo3d_alloc_size(&size);
    if (!s)
        return false;
    s->type = type;
    s->flags = invert;
    *raw = (uintptr_t)s; *bytes = size;
    return true;
}
bool ff_vive_mkst_attach(uint64_t stream, uint64_t raw, uint64_t size)
{
    AVStream *st = (AVStream *)(uintptr_t)stream;
    return !!av_packet_side_data_add(&st->codecpar->coded_side_data, &st->codecpar->nb_coded_side_data,
                                     AV_PKT_DATA_STEREO3D, (void *)(uintptr_t)raw, size, 0);
}
bool ff_vive_mkst_release(uint64_t raw)
{
    av_free((void *)(uintptr_t)raw);
    return true;
}
static int mkv_attach_stereo(AVStream *st, FFMkvStereoRead r)
{
    uint64_t status;
    vive_mkv_bind_stereo((uintptr_t)st, r.type, r.invert, (uint64_t)(int64_t)AVERROR(ENOMEM), &status);
    return (int64_t)status;
}
