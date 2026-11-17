/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg frame and channel-layout services for the checked MLP decoder.
 */
#ifdef VIVE_MLP_DECODE_LOCAL
#include VIVE_MLP_DECODE_LOCAL
#else
#include "vive_mlp_decode.h"
#endif
#if ARCH_X86
#include "libavutil/x86/cpu.h"
#endif

typedef struct MLPDecodeContext {
    const AVClass *class;
    AVChannelLayout downmix_layout;
    uint8_t state[40], streams[4 * 1376], fields[184];
    uint8_t samples[160 * 8 * 4], lsbs[160 * 8], noise[256];
} MLPDecodeContext;

typedef struct ViveMLPFrame {
    AVCodecContext *ctx;
    AVFrame *frame;
} ViveMLPFrame;

static ViveMLPFrame *mlp_job(uint64_t job) { return (ViveMLPFrame *)(uintptr_t)job; }

bool ff_vive_mlp_channels(uint64_t job, uint64_t *count)
{
    *count = mlp_job(job)->ctx->ch_layout.nb_channels;
    return true;
}

bool ff_vive_mlp_layout(uint64_t job, uint64_t mask)
{
    AVChannelLayout *layout = &mlp_job(job)->ctx->ch_layout;
    av_channel_layout_uninit(layout);
    av_channel_layout_from_mask(layout, mask);
    return true;
}

bool ff_vive_mlp_format(uint64_t job, uint64_t rate, uint64_t width,
                        uint64_t samples, uint64_t atmos)
{
    AVCodecContext *ctx = mlp_job(job)->ctx;
    ctx->sample_rate = rate;
    ctx->frame_size = samples;
    ctx->bits_per_raw_sample = width;
    ctx->sample_fmt = width > 16 ? AV_SAMPLE_FMT_S32 : AV_SAMPLE_FMT_S16;
    if (atmos)
        ctx->profile = AV_PROFILE_TRUEHD_ATMOS;
    return true;
}

bool ff_vive_mlp_frame(uint64_t job, const uint8_t *src, size_t size,
                       const uint8_t *assign, size_t assign_size,
                       const uint8_t *shifts, size_t shifts_size, uint64_t count,
                       uint64_t channels, uint64_t seed, uint64_t *status, uint64_t *checksum)
{
    ViveMLPFrame *out = mlp_job(job);
    out->frame->nb_samples = count;
    *checksum = seed;
    *status = ff_get_buffer(out->ctx, out->frame, 0);
    if (*status)
        return true;
    return vive_mlp_pack(src, size, out->frame->data[0], out->frame->linesize[0],
                         assign, assign_size, shifts, shifts_size, count, channels, seed,
                         out->ctx->sample_fmt == AV_SAMPLE_FMT_S32, HAVE_BIGENDIAN, checksum);
}

bool ff_vive_mlp_encoding(uint64_t job, uint64_t encoding, uint64_t *status)
{
    *status = ff_side_data_update_matrix_encoding(mlp_job(job)->frame, encoding);
    return true;
}

bool ff_vive_mlp_key(uint64_t job)
{
    mlp_job(job)->frame->flags |= AV_FRAME_FLAG_KEY;
    return true;
}

bool ff_vive_mlp_clear_downmix(uint64_t job)
{
    MLPDecodeContext *m = mlp_job(job)->ctx->priv_data;
    av_channel_layout_uninit(&m->downmix_layout);
    return true;
}

#include "mlp_decode_messages.h"

static av_cold int mlp_decode_init(AVCodecContext *ctx)
{
    MLPDecodeContext *m = ctx->priv_data;
    ViveMLPFrame job = { ctx, NULL };
    const AVChannelLayout *layout = &m->downmix_layout;
    const AVChannelLayout known[] = { AV_CHANNEL_LAYOUT_STEREO, AV_CHANNEL_LAYOUT_STEREO_DOWNMIX,
                                      AV_CHANNEL_LAYOUT_5POINT0, AV_CHANNEL_LAYOUT_5POINT1 };
    uint64_t mask = 0;
    unsigned dsp_modes = 0;
#if ARCH_X86
    int flags = av_get_cpu_flags();
#if HAVE_7REGS && HAVE_INLINE_ASM && HAVE_INLINE_ASM_NONLOCAL_LABELS
    dsp_modes = !!INLINE_MMX(flags);
#endif
#if ARCH_X86_64
    /* The registered SSE4 and AVX2/BMI2 rematrix kernels read complete
       four-lane groups, including weights retained across a major sync. */
    if (EXTERNAL_SSE4(flags) || (EXTERNAL_AVX2_FAST(flags) && (flags & AV_CPU_FLAG_BMI2)))
        dsp_modes |= 2;
#endif
#endif
    for (unsigned int i = 0; layout->nb_channels && i < FF_ARRAY_ELEMS(known); i++)
        if (!av_channel_layout_compare(layout, &known[i]))
            mask = known[i].u.mask;
    return vive_mlp_decoder_open((uintptr_t)&job, m->state, sizeof(m->state), m->streams, sizeof(m->streams),
                                 mask, layout->nb_channels, dsp_modes) ? 0 : AVERROR_INVALIDDATA;
}

static int read_access_unit(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    MLPDecodeContext *m = ctx->priv_data;
    ViveMLPFrame job = { ctx, frame };
    uint64_t status, produced;
    if (!vive_mlp_decoder_receive((uintptr_t)&job, packet->data, packet->size, m->state, sizeof(m->state),
                                  m->streams, sizeof(m->streams), m->fields, sizeof(m->fields),
                                  m->samples, sizeof(m->samples), m->lsbs, sizeof(m->lsbs),
                                  m->noise, sizeof(m->noise), ctx->codec_id == AV_CODEC_ID_TRUEHD,
                                  av_channel_layout_subset(&m->downmix_layout, UINT64_MAX),
                                  m->downmix_layout.nb_channels, AVERROR_INVALIDDATA, &status, &produced))
        return AVERROR_INVALIDDATA;
    *got = produced;
    return (int)status;
}

static av_cold void mlp_decode_flush(AVCodecContext *ctx)
{
    MLPDecodeContext *m = ctx->priv_data;
    vive_mlp_decoder_flush(m->state, sizeof(m->state), m->streams, sizeof(m->streams));
}
