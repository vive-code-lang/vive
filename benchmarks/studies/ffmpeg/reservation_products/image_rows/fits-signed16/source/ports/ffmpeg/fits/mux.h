/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fits_vive.h"
#include "fits_formats.h"

static int fits_write_packet(AVFormatContext *ctx, AVPacket *packet)
{
    FITSContext *s = ctx->priv_data;
    const AVCodecParameters *p = ctx->streams[0]->codecpar;
    uint8_t header[2880];
    unsigned planes, depth;
    if (!fits_planes(p->format, &planes, &depth) ||
        !vive_fits_write_header(header, sizeof(header), p->width, p->height, planes, depth, s->first_image))
        return AVERROR(EINVAL);
    avio_write(ctx->pb, header, sizeof(header));
    s->first_image = 0;
    avio_write(ctx->pb, packet->data, packet->size);
    return 0;
}
