/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_v4l2.h>

bool ff_vive_v4l2_entry(uint64_t index, uint64_t *pixel, uint64_t *codec, uint64_t *wire)
{
    const struct fmt_map *row = &ff_fmt_conversion_table[index];
    *pixel = (int)row->ff_fmt;
    *codec = row->codec_id;
    *wire = row->v4l2_fmt;
    return true;
}

uint32_t ff_fmt_ff2v4l(enum AVPixelFormat pixel, enum AVCodecID codec)
{
    uint64_t ret;
    return vive_v4l2_lookup(0, (int)pixel, codec, 0, (int)AV_PIX_FMT_NONE, &ret) ? ret : 0;
}

enum AVPixelFormat ff_fmt_v4l2ff(uint32_t wire, enum AVCodecID codec)
{
    uint64_t ret;
    return vive_v4l2_lookup(1, 0, codec, wire, (int)AV_PIX_FMT_NONE, &ret) ? (int)ret : AV_PIX_FMT_NONE;
}

enum AVCodecID ff_fmt_v4l2codec(uint32_t wire)
{
    uint64_t ret;
    return vive_v4l2_lookup(2, 0, 0, wire, (int)AV_PIX_FMT_NONE, &ret) ? ret : AV_CODEC_ID_NONE;
}
