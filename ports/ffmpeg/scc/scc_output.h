/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_scc.h>

typedef struct {
    AVFormatContext *format;
    uint8_t stamp[64];
    uint8_t word[4];
} SCCOutput;

bool ff_vive_scc_clock(uint64_t job, uint64_t ticks)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    avpriv_set_pts_info(output->format->streams[0], 64, 1, ticks);
    return true;
}

bool ff_vive_scc_signature(uint64_t job)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    avio_printf(output->format->pb, "Scenarist_SCC V1.0\n");
    return true;
}

bool ff_vive_scc_missing(uint64_t job)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    av_log(output->format, AV_LOG_WARNING, "Insufficient timestamps.\n");
    return true;
}

bool ff_vive_scc_timestamp(uint64_t job, uint64_t size)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    avio_write(output->format->pb, output->stamp, size);
    return true;
}

bool ff_vive_scc_inside(uint64_t job, uint64_t value)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    SCCContext *ctx = output->format->priv_data;
    ctx->inside = (int32_t)value;
    return true;
}

bool ff_vive_scc_byte(uint64_t job, uint64_t value)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    avio_w8(output->format->pb, value);
    return true;
}

bool ff_vive_scc_text(uint64_t job)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    avio_write(output->format->pb, output->word, sizeof(output->word));
    return true;
}

bool ff_vive_scc_count(uint64_t job, uint64_t value)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    SCCContext *ctx = output->format->priv_data;
    ctx->n = (int32_t)value;
    return true;
}

bool ff_vive_scc_previous(uint64_t job, uint64_t h, uint64_t m, uint64_t s, uint64_t f)
{
    SCCOutput *output = (void *)(uintptr_t)job;
    SCCContext *ctx = output->format->priv_data;
    ctx->prev_h = (int32_t)h;
    ctx->prev_m = (int32_t)m;
    ctx->prev_s = (int32_t)s;
    ctx->prev_f = (int32_t)f;
    return true;
}

static int scc_write_header(AVFormatContext *format)
{
    SCCOutput output = { .format = format };
    return vive_scc_writer_begin((uintptr_t)&output) ? 0 : AVERROR_INVALIDDATA;
}

static int scc_write_packet(AVFormatContext *format, AVPacket *pkt)
{
    SCCContext *ctx = format->priv_data;
    SCCOutput output = { .format = format };
    size_t size = pkt->size < 0 ? 0 : pkt->size;
    return vive_scc_writer_packet((uintptr_t)&output, pkt->data, size, output.stamp,
                                  sizeof(output.stamp), output.word, sizeof(output.word), pkt->pts,
                                  ctx->prev_h, ctx->prev_m, ctx->prev_s, ctx->prev_f,
                                  ctx->inside, ctx->n) ? 0 : AVERROR_INVALIDDATA;
}
