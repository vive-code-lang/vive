/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native descriptors and the selected numerical kernels for one decoder instance. */
#include "vive_mpa_decoder.h"

typedef struct MpaDecoderJob {
    ViveMpaDecoderHost host;
    MPADecodeContext *s;
    const uint8_t *packet;
    int size;
    OUT_INT **planes;
    int16_t *exponents;
} MpaDecoderJob;

static MPADecodeContext *decoder_ctx(ViveMpaDecoderHost *host)
{
    return ((MpaDecoderJob *)host)->s;
}

static int decoder_float_dsp(ViveMpaDecoderHost *host)
{
#if USE_FLOATS
    MPADecodeContext *s = decoder_ctx(host);
    AVFloatDSPContext *dsp = avpriv_float_dsp_alloc(s->avctx->flags & AV_CODEC_FLAG_BITEXACT);
    if (!dsp)
        return AVERROR(ENOMEM);
    s->butterflies_float = dsp->butterflies_float;
    av_free(dsp);
#endif
    return 0;
}

static void decoder_configure(ViveMpaDecoderHost *host, bool packed, bool adu)
{
    static AVOnce once = AV_ONCE_INIT;
    MPADecodeContext *s = decoder_ctx(host);
    ff_mpadsp_init(&s->mpadsp);
    s->avctx->sample_fmt = packed ? OUT_FMT : OUT_FMT_P;
    s->err_recognition = s->avctx->err_recognition;
    if (adu)
        s->adu_mode = 1;
    ff_thread_once(&once, decode_init_static);
}

static void decoder_input(ViveMpaDecoderHost *host, unsigned offset, unsigned bytes,
                          unsigned samples, bool crc)
{
    MpaDecoderJob *job = (MpaDecoderJob *)host;
    MPADecodeContext *s = job->s;
    init_get_bits(&s->gb, job->packet + offset, bytes * 8);
    if (crc)
        s->crc = get_bits(&s->gb, 16);
    if (samples)
        s->avctx->frame_size = samples;
}

static int decoder_side(ViveMpaDecoderHost *host, int *granules, int *back)
{
    return vive_mp3_granules(decoder_ctx(host), granules, back);
}

static int decoder_history_begin(ViveMpaDecoderHost *host, int back, int granules, int *first)
{
    return history_begin(decoder_ctx(host), back, granules, 1, first);
}

static int decoder_scales(ViveMpaDecoderHost *host, unsigned ch, unsigned gr, int *start, int *length)
{
    MPADecodeContext *s = decoder_ctx(host);
    GranuleDef *g = &s->granules[ch][gr];
    *start = get_bits_count(&s->gb);
    *length = g->part2_3_length;
    return vive_mp3_scales(s, g, ch, *start);
}

static int decoder_exponents(ViveMpaDecoderHost *host, unsigned ch, unsigned gr)
{
    MpaDecoderJob *job = (MpaDecoderJob *)host;
    return vive_mp3_exponents_for(job->s, &job->s->granules[ch][gr], job->exponents);
}

static int decoder_entropy(ViveMpaDecoderHost *host, unsigned ch, unsigned gr, int end)
{
    MpaDecoderJob *job = (MpaDecoderJob *)host;
    return huffman_decode(job->s, &job->s->granules[ch][gr], job->exponents, end, 1);
}

static int decoder_stereo(ViveMpaDecoderHost *host, unsigned gr)
{
    MPADecodeContext *s = decoder_ctx(host);
    GranuleDef *left = &s->granules[0][gr], *right = &s->granules[1][gr];
    int status = vive_mp3_stereo(s, left, right);
    if (!status)
        compute_stereo(s, left, right);
    return status;
}

static int decoder_reorder(ViveMpaDecoderHost *host, unsigned ch, unsigned gr)
{
    MPADecodeContext *s = decoder_ctx(host);
    GranuleDef *g = &s->granules[ch][gr];
    uint8_t scratch[3 * 66 * 4];
    uint64_t count;
    return vive_mp3_reorder((uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid), scratch, sizeof(scratch),
                            s->sample_rate_index, g->block_type, g->switch_point, &count)
        ? 0 : AVERROR_INVALIDDATA;
}

static int decoder_antialias(ViveMpaDecoderHost *host, unsigned ch, unsigned gr)
{
    MPADecodeContext *s = decoder_ctx(host);
    GranuleDef *g = &s->granules[ch][gr];
#if USE_FLOATS
    if (!vive_mp3_float_aa(g))
        compute_antialias(s, g);
#elif HAVE_MIPSDSP
    compute_antialias(s, g);
#else
    uint64_t count;
    if (!vive_mp3_antialias_fixed((uint8_t *)g->sb_hybrid, sizeof(g->sb_hybrid), g->block_type,
                                  g->switch_point, HAVE_BIGENDIAN, &count))
        return AVERROR_INVALIDDATA;
#endif
    return 0;
}

static int decoder_hybrid(ViveMpaDecoderHost *host, unsigned ch, unsigned gr)
{
    MPADecodeContext *s = decoder_ctx(host);
    GranuleDef *g = &s->granules[ch][gr];
    INTFLOAT *samples = &s->sb_samples[ch][gr * 18][0];
#if USE_FLOATS
    compute_imdct(s, g, samples, s->mdct_buf[ch]);
    return 0;
#else
    return vive_mp3_imdct(g, samples, s->mdct_buf[ch]);
#endif
}

static int decoder_position(ViveMpaDecoderHost *host)
{
    return get_bits_count(&decoder_ctx(host)->gb);
}

static void decoder_skip(ViveMpaDecoderHost *host, int bits)
{
    skip_bits_long(&decoder_ctx(host)->gb, bits);
}

static int decoder_subbands(ViveMpaDecoderHost *host)
{
    return vive_mpa_decode_subbands(decoder_ctx(host));
}

static int decoder_history_finish(ViveMpaDecoderHost *host, int slots)
{
    MpaDecoderJob *job = (MpaDecoderJob *)host;
    return history_finish(job->s, job->packet + HEADER_SIZE, job->size - HEADER_SIZE, slots);
}

static int decoder_output(ViveMpaDecoderHost *host)
{
    MpaDecoderJob *job = (MpaDecoderJob *)host;
    AVFrame *frame = job->s->frame;
    int status;
    frame->nb_samples = job->s->avctx->frame_size;
    status = ff_get_buffer(job->s->avctx, frame, 0);
    if (status >= 0)
        job->planes = (OUT_INT **)frame->extended_data;
    return status;
}

static int decoder_layout(ViveMpaDecoderHost *host)
{
    return decoder_ctx(host)->avctx->sample_fmt == OUT_FMT_P;
}

static int decoder_synthesize(ViveMpaDecoderHost *host, unsigned ch, unsigned slot, unsigned plane,
                              unsigned offset, unsigned stride)
{
    MpaDecoderJob *job = (MpaDecoderJob *)host;
    MPADecodeContext *s = job->s;
    OUT_INT *pcm = job->planes[plane] + offset;
#if USE_FLOATS
    if (!vive_mp3_float_slot(s, ch, slot, pcm, stride))
        ff_mpa_synth_filter_float(&s->mpadsp, s->synth_buf[ch], &s->synth_buf_offset[ch],
                                  ff_mpa_synth_window_float, &s->dither_state, pcm, stride,
                                  s->sb_samples[ch][slot]);
    return 0;
#else
    return vive_mp3_synthesis(s, ch, slot, pcm, stride);
#endif
}

static const ViveMpaDecoderOps decoder_ops = {
    decoder_float_dsp, decoder_configure, decoder_input, decoder_side, decoder_history_begin,
    decoder_scales, decoder_exponents, decoder_entropy, decoder_stereo, decoder_reorder,
    decoder_antialias, decoder_hybrid, decoder_position, decoder_skip, decoder_subbands,
    decoder_history_finish, decoder_output, decoder_layout, decoder_synthesize,
};

static av_cold int decode_ctx_init(AVCodecContext *avctx, MPADecodeContext *s)
{
    MpaDecoderJob job = { .host = { &decoder_ops }, .s = s };
    uint64_t status;
    s->avctx = avctx;
    return vive_mpa_decoder_open((uintptr_t)&job, USE_FLOATS, avctx->request_sample_fmt == OUT_FMT,
                                 avctx->codec_id == AV_CODEC_ID_MP3ON4,
                                 avctx->codec_id == AV_CODEC_ID_MP3ADU, &status)
        ? (int)status : AVERROR_EXTERNAL;
}

static int mp_decode_frame(MPADecodeContext *s, OUT_INT **planes, const uint8_t *data, int size)
{
    int16_t exponents[576];
    MpaDecoderJob job = { { &decoder_ops }, s, data, size, planes, exponents };
    uint64_t status;
    return vive_mpa_decoder_frame((uintptr_t)&job, size, s->layer, s->lsf, s->nb_channels,
                                  s->mode == MPA_JSTEREO, s->error_protection, !!planes,
                                  sizeof(OUT_INT), &status)
        ? (int)status : AVERROR_EXTERNAL;
}

static av_cold void mp_flush(MPADecodeContext *s)
{
    uint64_t saved, dither;
    av_assert0(vive_mpa_decoder_flush((uint8_t *)s->synth_buf, sizeof(s->synth_buf),
                                      (uint8_t *)s->mdct_buf, sizeof(s->mdct_buf), &saved, &dither));
    s->last_buf_size = (int)saved;
    s->dither_state = (int)dither;
}
