/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_latm_mux.h>

typedef struct LATMMuxJob {
    AVFormatContext *s;
    LATMContext *ctx;
    AVPacket *packet;
    const uint8_t *config;
    size_t config_size;
    int error;
} LATMMuxJob;

static LATMMuxJob *latm_job(uint64_t h) { return (LATMMuxJob *)(uintptr_t)h; }

bool ff_latm_mux_offset(uint64_t h, uint64_t offset, uint64_t parsed)
{
    latm_job(h)->ctx->off = parsed ? (int)offset : AVERROR_INVALIDDATA;
    return true;
}

bool ff_latm_mux_remember(uint64_t h, uint64_t object, uint64_t channels)
{
    LATMContext *ctx = latm_job(h)->ctx;
    ctx->object_type = object;
    ctx->channel_conf = channels;
    return true;
}

bool ff_latm_mux_retain(uint64_t h)
{
    LATMMuxJob *j = latm_job(h);
    AVCodecParameters *par = j->s->streams[0]->codecpar;
    int err = ff_alloc_extradata(par, j->config_size);
    if (err < 0) {
        j->error = err;
        return false;
    }
    memcpy(par->extradata, j->config, j->config_size);
    return true;
}

bool ff_latm_mux_counter(uint64_t h, uint64_t counter)
{
    latm_job(h)->ctx->counter = counter;
    return true;
}

bool ff_latm_mux_raw(uint64_t h)
{
    LATMMuxJob *j = latm_job(h);
    j->error = ff_raw_write_packet(j->s, j->packet);
    return j->error >= 0;
}

bool ff_latm_mux_emit(uint64_t h, uint64_t length)
{
    LATMMuxJob *j = latm_job(h);
    avio_write(j->s->pb, j->ctx->buffer, 3);
    avio_write(j->s->pb, j->ctx->buffer + 3, length);
    return true;
}

bool ff_latm_mux_error(uint64_t h, uint64_t reason, uint64_t detail)
{
    LATMMuxJob *j = latm_job(h);
    switch (reason) {
    case 2: av_log(j->s, AV_LOG_ERROR, "Invalid chan_config %d\n", (int)detail); break;
    case 3: av_log(j->s, AV_LOG_ERROR, "Invalid sample rate %d\n", (int)detail); break;
    case 4: av_log(j->s, AV_LOG_ERROR, "Extradata is larger than currently supported.\n"); break;
    case 5: av_log(j->s, AV_LOG_ERROR, "BUG: ALS offset is not byte-aligned\n"); break;
    case 6: av_log(j->s, AV_LOG_ERROR, "Muxing MPEG-4 AOT %d in LATM is not supported\n", (int)detail); break;
    case 7:
        av_log(j->s, AV_LOG_ERROR, "Only AAC, LATM and ALS are supported\n");
        j->error = AVERROR(EINVAL);
        break;
    case 8: av_log(j->s, AV_LOG_ERROR, "LATM packet size larger than maximum size 0x1fff\n"); break;
    }
    return false;
}

static int latm_write_header(AVFormatContext *s)
{
    const AVCodecParameters *par = s->streams[0]->codecpar;
    LATMMuxJob job = { .s = s, .ctx = s->priv_data, .error = AVERROR_INVALIDDATA };
    int kind = par->codec_id == AV_CODEC_ID_AAC_LATM ? 1 :
               (par->codec_id == AV_CODEC_ID_AAC || par->codec_id == AV_CODEC_ID_MP4ALS) ? 2 : 0;
    return vive_latm_mux_header((uintptr_t)&job, par->extradata, par->extradata_size, kind) ? 0 : job.error;
}

static int latm_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    AVCodecParameters *par = s->streams[0]->codecpar;
    LATMContext *ctx = s->priv_data;
    LATMMuxJob job = { .s = s, .ctx = ctx, .packet = pkt, .config = par->extradata,
                       .config_size = par->extradata_size, .error = AVERROR_INVALIDDATA };
    if (!job.config)
        job.config = av_packet_get_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, &job.config_size);
    return vive_latm_mux_packet((uintptr_t)&job, pkt->data, pkt->size, job.config, job.config_size,
                                ctx->buffer, sizeof(ctx->buffer), par->codec_id == AV_CODEC_ID_AAC_LATM,
                                !!par->extradata, ctx->object_type, ctx->channel_conf, ctx->off,
                                ctx->counter, ctx->mod) ? 0 : job.error;
}

static int latm_check_bitstream(AVFormatContext *s, AVStream *st, const AVPacket *pkt)
{
    uint64_t needed;
    if (!vive_latm_mux_filter(pkt->data, pkt->size, st->codecpar->codec_id == AV_CODEC_ID_AAC, &needed))
        return AVERROR_INVALIDDATA;
    return needed ? ff_stream_add_bitstream_filter(st, "aac_adtstoasc", NULL) : 1;
}
