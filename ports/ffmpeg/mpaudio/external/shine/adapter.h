/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_mpa_shine_api.h"
#include "vive_mpa_header_observer.h"

typedef struct ShineFrame {
    AVCodecContext *avctx;
    SHINEContext *s;
    AVPacket *packet;
    const AVFrame *frame;
    const uint8_t *encoded;
} ShineFrame;

static ShineFrame *shine_call(uint64_t job) { return (ShineFrame *)(uintptr_t)job; }

bool ff_vive_shine_defaults(uint64_t job, uint64_t *kbps)
{
    shine_mpeg_t *mpeg = &shine_call(job)->s->config.mpeg;
    shine_set_config_mpeg_defaults(mpeg);
    *kbps = mpeg->bitr;
    return true;
}

bool ff_vive_shine_config(uint64_t job, uint64_t rate, uint64_t kbps, uint64_t mode, uint64_t channels, uint64_t *rc)
{
    shine_config_t *cfg = &shine_call(job)->s->config;
    cfg->mpeg.bitr = kbps;
    cfg->mpeg.mode = mode;
    cfg->wave.samplerate = rate;
    cfg->wave.channels = channels;
    *rc = shine_check_config(cfg->wave.samplerate, cfg->mpeg.bitr);
    return true;
}

bool ff_vive_shine_start(uint64_t job, uint64_t *started)
{
    SHINEContext *s = shine_call(job)->s;
    s->shine = shine_initialise(&s->config);
    *started = !!s->shine;
    return true;
}

bool ff_vive_shine_frame_size(uint64_t job, uint64_t *size)
{
    *size = shine_samples_per_pass(shine_call(job)->s->shine);
    return true;
}

bool ff_vive_shine_queue_init(uint64_t job, uint64_t samples)
{
    ShineFrame *call = shine_call(job);
    call->avctx->frame_size = samples;
    ff_af_queue_init(call->avctx, &call->s->afq);
    return true;
}

bool ff_vive_shine_data(uint64_t job, uint64_t *bytes)
{
    ShineFrame *call = shine_call(job);
    int written;
    call->encoded = shine_encode_buffer(call->s->shine, (int16_t **)call->frame->data, &written);
    *bytes = written;
    return true;
}

bool ff_vive_shine_flush(uint64_t job, uint64_t *bytes)
{
    ShineFrame *call = shine_call(job);
    int written;
    call->encoded = shine_flush(call->s->shine, &written);
    *bytes = written;
    return true;
}

bool ff_vive_shine_copy(uint64_t job, uint64_t offset, uint64_t len, uint64_t end)
{
    ShineFrame *call = shine_call(job);
    memcpy(call->s->buffer + offset, call->encoded, len);
    call->s->buffer_index = end;
    return true;
}

bool ff_vive_shine_queue_add(uint64_t job, uint64_t *rc)
{
    ShineFrame *call = shine_call(job);
    *rc = ff_af_queue_add(&call->s->afq, call->frame);
    return true;
}

bool ff_vive_shine_queue_count(uint64_t job, uint64_t *n)
{
    *n = shine_call(job)->s->afq.frame_count;
    return true;
}

bool ff_vive_shine_header(uint64_t job, uint64_t *raw)
{
    *raw = AV_RB32(shine_call(job)->s->buffer);
    return true;
}

bool ff_vive_shine_packet(uint64_t job, uint64_t len, uint64_t *rc)
{
    ShineFrame *call = shine_call(job);
    *rc = ff_get_encode_buffer(call->avctx, call->packet, len, 0);
    return true;
}

bool ff_vive_shine_move(uint64_t job, uint64_t len, uint64_t remaining)
{
    ShineFrame *call = shine_call(job);
    memcpy(call->packet->data, call->s->buffer, len);
    call->s->buffer_index = remaining;
    memmove(call->s->buffer, call->s->buffer + len, remaining);
    return true;
}

bool ff_vive_shine_queue_remove(uint64_t job)
{
    ShineFrame *call = shine_call(job);
    ff_af_queue_remove(&call->s->afq, call->avctx->frame_size, &call->packet->pts, &call->packet->duration);
    return true;
}

bool ff_vive_shine_log(uint64_t job, uint64_t reason)
{
    static const char *const messages[] = {"invalid configuration\n", "internal buffer too small\n", "free format output not supported\n"};
    av_log(shine_call(job)->avctx, AV_LOG_ERROR, "%s", messages[reason]);
    return true;
}

bool ff_vive_shine_queue_close(uint64_t job) { ff_af_queue_close(&shine_call(job)->s->afq); return true; }
bool ff_vive_shine_release(uint64_t job) { shine_close(shine_call(job)->s->shine); return true; }

static av_cold int libshine_encode_init(AVCodecContext *avctx)
{
    ShineFrame call = { avctx, avctx->priv_data };
    uint64_t status;
    return vive_mpa_shine_open((uintptr_t)&call, avctx->bit_rate, avctx->sample_rate,
                               avctx->ch_layout.nb_channels, &status) ? (int)status : AVERROR_EXTERNAL;
}

static int libshine_encode_frame(AVCodecContext *avctx, AVPacket *avpkt, const AVFrame *frame, int *got)
{
    ShineFrame call = { avctx, avctx->priv_data, avpkt, frame };
    uint8_t fields[48];
    uint64_t status, produced;
    if (!vive_mpa_shine_encode(VIVE_MPA_HEADER_OBSERVER, (uintptr_t)&call, !!frame, call.s->buffer_index, sizeof(call.s->buffer),
                               AVERROR_BUG, fields, sizeof(fields), &status, &produced)) return AVERROR_EXTERNAL;
    if (produced) *got = 1;
    return (int)status;
}

static av_cold int libshine_encode_close(AVCodecContext *avctx)
{
    ShineFrame call = { avctx, avctx->priv_data };
    return vive_mpa_shine_close((uintptr_t)&call) ? 0 : AVERROR_EXTERNAL;
}
