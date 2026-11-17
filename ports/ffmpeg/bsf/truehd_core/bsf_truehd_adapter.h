/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_bsf_truehd.h>

typedef struct TrueHDCoreContext {
    unsigned streams;
} TrueHDCoreContext;

typedef struct {
    AVBSFContext *ctx;
    AVPacket *packet;
    uint8_t prefix[4 + 28 + 3 * 4];
    int error;
} TrueHDCall;

bool ff_vive_truehd_store_streams(uint64_t ref, uint64_t count)
{
    TrueHDCall *op = (TrueHDCall *)(uintptr_t)ref;
    TrueHDCoreContext *s = op->ctx->priv_data;
    s->streams = count;
    return true;
}

bool ff_vive_truehd_major_error(uint64_t ref, uint64_t checksum)
{
    TrueHDCall *op = (TrueHDCall *)(uintptr_t)ref;
    if (checksum) {
        av_log(op->ctx, AV_LOG_ERROR, "major sync info header checksum error\n");
    } else {
        av_log(op->ctx, AV_LOG_ERROR, "packet too short, unable to read major sync\n");
        op->error = -1;
    }
    return false;
}

bool ff_vive_truehd_writable(uint64_t ref, uint64_t offset, uint64_t size)
{
    TrueHDCall *op = (TrueHDCall *)(uintptr_t)ref;
    AVPacket *p = op->packet;
    p->data += offset;
    p->size = size;
    int ret = av_packet_make_writable(p);
    if (ret < 0)
        op->error = ret;
    return ret >= 0;
}

bool ff_vive_truehd_publish(uint64_t ref, uint64_t used)
{
    TrueHDCall *op = (TrueHDCall *)(uintptr_t)ref;
    return vive_bsf_truehd_copy(op->prefix, used, op->packet->data, op->packet->size);
}

static int truehd_core_filter(AVBSFContext *ctx, AVPacket *p)
{
    TrueHDCoreContext *s = ctx->priv_data;
    TrueHDCall op = { .ctx = ctx, .packet = p, .error = AVERROR_INVALIDDATA };
    const uint32_t *crc = ff_vive_truehd_crc_table();
    int ret = ff_bsf_get_packet_ref(ctx, p);
    if (ret < 0)
        return ret;
    if (vive_bsf_truehd_filter((uintptr_t)&op, p->data, p->size, (const uint8_t *)crc,
                               256 * sizeof(*crc), op.prefix, sizeof(op.prefix), HAVE_BIGENDIAN, s->streams))
        return 0;
    av_packet_unref(p);
    return op.error;
}

static void truehd_core_flush(AVBSFContext *ctx)
{
    TrueHDCoreContext *s = ctx->priv_data;
    s->streams = 0;
}
