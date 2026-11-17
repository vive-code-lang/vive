/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_audio_duration.h>

typedef struct ArProfile {
    unsigned exact, estimate, mode, a, b, c, d;
} ArProfile;
#include <codec_audio_profiles.h>
#define AR_SIGN(x) ((uint64_t)(int64_t)(x))
#define AR_CALL(name, ...) av_assert0(vive_acdur_##name(__VA_ARGS__))

int av_get_exact_bits_per_sample(enum AVCodecID id)
{
    const ArProfile *p=ar_profile(id);
    uint64_t bits;
    AR_CALL(bits,p->exact,p->estimate,0,&bits);
    return (int)bits;
}
int av_get_bits_per_sample(enum AVCodecID id)
{
    const ArProfile *p=ar_profile(id);
    uint64_t bits;
    AR_CALL(bits,p->exact,p->estimate,1,&bits);
    return (int)bits;
}
enum AVCodecID av_get_pcm_codec(enum AVSampleFormat format, int be)
{
    uint64_t column;
    return vive_acdur_pcm((unsigned)format,FF_ARRAY_ELEMS(ar_pcm),AR_SIGN(be),AV_NE(1,0),&column)
           ? ar_pcm[format][column] : AV_CODEC_ID_NONE;
}
static int ar_measure(enum AVCodecID id, int rate, int channels, int align, uint32_t tag,
                      int bits, int64_t bitrate, const uint8_t *extra, int frame_size, int bytes)
{
    const ArProfile *p=ar_profile(id);
    uint64_t samples;
    AR_CALL(duration,p->exact,p->mode,p->a,p->b,p->c,p->d,AR_SIGN(rate),AR_SIGN(channels),AR_SIGN(align),
            tag,AR_SIGN(bits),AR_SIGN(bitrate),!!extra,AR_SIGN(frame_size),AR_SIGN(bytes),&samples);
    return (int)samples;
}
#define AR_FIELDS(s) (s)->codec_id, (s)->sample_rate, (s)->ch_layout.nb_channels, (s)->block_align, (s)->codec_tag, \
                     (s)->bits_per_coded_sample, (s)->bit_rate, (s)->extradata, (s)->frame_size
int av_get_audio_frame_duration(AVCodecContext *ctx, int bytes)
{ return ar_measure(AR_FIELDS(ctx),bytes); }
int av_get_audio_frame_duration2(AVCodecParameters *par, int bytes)
{ return ar_measure(AR_FIELDS(par),bytes); }
bool ff_vive_acdur_pixel_bits(uint64_t format, uint64_t *bits)
{
    const AVPixFmtDescriptor *d=av_pix_fmt_desc_get((enum AVPixelFormat)format);
    *bits=d ? av_get_bits_per_pixel(d) : 0;
    return true;
}
int64_t ff_guess_coded_bitrate(AVCodecContext *s)
{
    uint64_t bits;
    AR_CALL(bitrate,(unsigned)s->pix_fmt,AR_SIGN(s->bits_per_coded_sample),AR_SIGN(s->width),AR_SIGN(s->height),
            AR_SIGN(s->framerate.num),AR_SIGN(s->framerate.den),AR_SIGN(s->time_base.num),AR_SIGN(s->time_base.den),&bits);
    return (int64_t)bits;
}
