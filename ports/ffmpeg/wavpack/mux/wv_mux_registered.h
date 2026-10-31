/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_mux_exports.h"

static AVFormatContext *wv_output(uint64_t handle) { return (void *)(uintptr_t)handle; }

bool ff_vive_wvm_count(uint64_t handle, uint64_t samples)
{
    WvMuxContext *s = wv_output(handle)->priv_data;
    s->samples = samples;
    return true;
}

bool ff_vive_wvm_write(uint64_t handle, uint64_t packet_handle)
{
    const AVPacket *packet = (const void *)(uintptr_t)packet_handle;
    avio_write(wv_output(handle)->pb, packet->data, packet->size);
    return true;
}

bool ff_vive_wvm_patch(uint64_t handle, uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    AVIOContext *io = wv_output(handle)->pb;
    avio_w8(io, a);
    avio_w8(io, b);
    avio_w8(io, c);
    avio_w8(io, d);
    return true;
}

bool ff_vive_wvm_tell(uint64_t handle, uint64_t *position)
{
    *position = avio_tell(wv_output(handle)->pb);
    return true;
}

bool ff_vive_wvm_seek(uint64_t handle, uint64_t position)
{
    avio_seek(wv_output(handle)->pb, position, SEEK_SET);
    return true;
}

bool ff_vive_wvm_tags(uint64_t handle)
{
    ff_ape_write_tag(wv_output(handle));
    return true;
}

static int wv_write_packet(AVFormatContext *ctx, AVPacket *packet)
{
    WvMuxContext *s = ctx->priv_data;
    size_t size = packet->data && packet->size > 0 ? packet->size : 0;
    if (packet->buf) {
        uintptr_t offset = (uintptr_t)packet->data - (uintptr_t)packet->buf->data;
        size = offset > packet->buf->size ? 0 : FFMIN(size, packet->buf->size - offset);
    }
    uint64_t status;
    if (!vive_wv_mux_packet((uintptr_t)ctx, (uintptr_t)packet, packet->data, size, packet->size, s->samples, AVERROR(EINVAL), &status))
        return AVERROR_EXTERNAL;
    if (status)
        av_log(ctx, AV_LOG_ERROR, "Invalid WavPack packet.\n");
    return (int)status;
}

static av_cold int wv_write_trailer(AVFormatContext *ctx)
{
    WvMuxContext *s = ctx->priv_data;
    uint8_t prefix[4];
    return vive_wv_mux_trailer((uintptr_t)ctx, ctx->pb->seekable & AVIO_SEEKABLE_NORMAL, s->samples, prefix, sizeof(prefix))
        ? 0 : AVERROR_EXTERNAL;
}
