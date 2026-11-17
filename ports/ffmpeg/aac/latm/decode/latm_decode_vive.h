/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct {
    struct LATMContext *latm;
    AVCodecContext *avctx;
    GetBitContext *bits, copy;
    OutputConfiguration config;
    int *mux_length;
} AACTransport;

static AACTransport *aac_transport(uint64_t job) { return (AACTransport *)(uintptr_t)job; }

bool ff_latmd_prefix(uint64_t job, uint64_t pos, uint64_t version, uint64_t length)
{
    AACTransport *s = aac_transport(job);
    s->latm->audio_mux_version_A = version;
    *s->mux_length = length;
    skip_bits_long(s->bits, pos);
    return true;
}

bool ff_latmd_position(uint64_t job, uint64_t *pos)
{
    *pos = get_bits_count(aac_transport(job)->bits);
    return true;
}

bool ff_latmd_parse_asc(uint64_t job, uint64_t start, uint64_t length, uint64_t bounded, uint64_t *end)
{
    AACTransport *s = aac_transport(job);
    GetBitContext asc = *s->bits;
    if (bounded) {
        init_get_bits(&asc, s->bits->buffer, start + length);
        skip_bits_long(&asc, start);
    }
    int result = decode_audio_specific_config_gb(NULL, s->avctx, &s->config, &asc, start, !!bounded);
    *end = (int64_t)result;
    return result >= 0;
}

bool ff_latmd_config(uint64_t job, uint64_t *initialized, uint64_t *rate, uint64_t *new_rate,
                     uint64_t *channels, uint64_t *new_channels)
{
    AACTransport *s = aac_transport(job);
    const MPEG4AudioConfig *old = &s->latm->aac_ctx.oc[1].m4ac;
    *initialized = s->latm->initialized;
    *rate = old->sample_rate;
    *channels = old->chan_config;
    *new_rate = s->config.m4ac.sample_rate;
    *new_channels = s->config.m4ac.chan_config;
    return true;
}

bool ff_latmd_frame_state(uint64_t job, uint64_t *kind, uint64_t *length)
{
    struct LATMContext *ctx = aac_transport(job)->latm;
    *kind = ctx->frame_length_type;
    *length = ctx->frame_length;
    return true;
}

bool ff_latmd_message(uint64_t job, uint64_t code, uint64_t a, uint64_t b)
{
    AVCodecContext *ctx = aac_transport(job)->avctx;
    switch (code) {
    case 0: av_log(ctx, AV_LOG_DEBUG, "no decoder config found\n"); break;
    case 1: avpriv_request_sample(ctx, "Multiple programs"); break;
    case 2: avpriv_request_sample(ctx, "Multiple layers"); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "incomplete frame\n"); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "frame length mismatch %d << %d\n", (int)a, (int)b); break;
    case 5: av_log(ctx, AV_LOG_INFO, "audio config changed (sample_rate=%d, chan_config=%d)\n", (int)a, (int)b); break;
    case 6: av_log(ctx, AV_LOG_DEBUG, "initializing latmctx\n"); break;
    }
    return true;
}

bool ff_latmd_reset(uint64_t job) { aac_transport(job)->latm->initialized = 0; return true; }

bool ff_latmd_capacity(uint64_t job, uint64_t *count)
{
    *count = (int64_t)aac_transport(job)->avctx->extradata_size;
    return true;
}

bool ff_latmd_reserve(uint64_t job, uint64_t n)
{
    AVCodecContext *ctx = aac_transport(job)->avctx;
    av_free(ctx->extradata);
    ctx->extradata = av_malloc(n + AV_INPUT_BUFFER_PADDING_SIZE);
    return ctx->extradata != NULL;
}

bool ff_latmd_begin_copy(uint64_t job, uint64_t n)
{
    AACTransport *s = aac_transport(job);
    s->avctx->extradata_size = n;
    s->copy = *s->bits;
    return true;
}

bool ff_latmd_copy_octet(uint64_t job, uint64_t i)
{
    AACTransport *s = aac_transport(job);
    s->avctx->extradata[i] = get_bits(&s->copy, 8);
    return true;
}

bool ff_latmd_pad(uint64_t job, uint64_t n)
{
    memset(aac_transport(job)->avctx->extradata + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}

bool ff_latmd_advance(uint64_t job, uint64_t count)
{
    skip_bits_long(aac_transport(job)->bits, count);
    return true;
}

bool ff_latmd_finish(uint64_t job, uint64_t pos, uint64_t kind, uint64_t length)
{
    AACTransport *s = aac_transport(job);
    s->latm->frame_length_type = kind;
    s->latm->frame_length = length;
    skip_bits_long(s->bits, (int)pos - get_bits_count(s->bits));
    return true;
}

static int latm_decode_transport(struct LATMContext *ctx, AVPacket *pkt, GetBitContext *gb, int *mux_length)
{
    AACTransport s = { .latm = ctx, .avctx = ctx->aac_ctx.avctx, .bits = gb, .mux_length = mux_length };
    const int errors[] = { 0, 1, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, AVERROR(ENOMEM) };
    uint64_t result;
    return vive_latmd_transport((uintptr_t)&s, pkt->data, pkt->size, vive_latmd_limit(gb),
                                ctx->audio_mux_version_A, !!s.avctx->extradata, &result)
            ? errors[result] : AVERROR_INVALIDDATA;
}
