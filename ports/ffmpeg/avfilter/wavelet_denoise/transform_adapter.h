/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAVELET_TRANSFORM_ADAPTER_H
#define VIVE_WAVELET_TRANSFORM_ADAPTER_H
#include "wavelet.h"
#include "libavutil/intfloat.h"

typedef struct WaveletJob {
    AVFilterContext *ctx;
    AVFrame *frame[3];
    int ch;
} WaveletJob;

static WaveletJob *vwt_job(uint64_t job) { return (WaveletJob *)(uintptr_t)job; }
static AudioFWTDNContext *vwt_priv(uint64_t job) { return vwt_job(job)->ctx->priv; }
static ChannelParams *vwt_cp(uint64_t job) { return vwt_priv(job)->cp + vwt_job(job)->ch; }

static double *vwt_plane(uint64_t job, uint64_t slot)
{
    ChannelParams *cp = vwt_cp(job);
    switch (slot) {
    case 0:
    case 1: return (double *)vwt_job(job)->frame[slot]->extended_data[vwt_job(job)->ch];
    case 2: return cp->temp_in;
    case 3: return cp->tempa;
    case 4: return cp->tempd;
    case 5: return cp->prev;
    case 6: return cp->overlap;
    default:
        slot -= 7;
        return slot <= vwt_priv(job)->levels ? cp->output_coefs[slot] :
               cp->filter_coefs[slot - vwt_priv(job)->levels - 1];
    }
}
static size_t vwt_length(uint64_t job, uint64_t slot)
{
    ChannelParams *cp = vwt_cp(job);
    switch (slot) {
    case 0:
    case 1: return vwt_job(job)->frame[slot]->nb_samples;
    case 2: return cp->temp_in_max_length;
    case 3:
    case 4: return cp->tempa_len_max;
    case 5: return vwt_priv(job)->prev_length;
    case 6: return vwt_priv(job)->overlap_length;
    default:
        slot -= 7;
        return slot <= vwt_priv(job)->levels ? cp->output_length[slot] :
               cp->filter_length[slot - vwt_priv(job)->levels - 1];
    }
}
bool vwt_resize(uint64_t job, uint64_t level, uint64_t filtered, uint64_t count, uint64_t padding)
{
    ChannelParams *cp = vwt_cp(job);
    double **bank = filtered ? cp->filter_coefs : cp->output_coefs;
    double **owner = filtered ? cp->subbands_to_free : cp->output_coefs;
    int *length = (filtered ? cp->filter_length : cp->output_length) + level;
    if (count > (unsigned)*length) {
        av_freep(&owner[level]);
        *length = 0;
        owner[level] = av_calloc(padding + count + 1, sizeof(double));
        if (!owner[level])
            return false;
        bank[level] = owner[level] + padding;
    } else if (count < (unsigned)*length) {
        memset(bank[level] + count, 0, (*length - count) * sizeof(double));
    }
    *length = count;
    return true;
}
bool vwt_work(uint64_t job, uint64_t slot, uint64_t count)
{
    ChannelParams *cp = vwt_cp(job);
    double **plane = slot == 2 ? &cp->temp_in : slot == 3 ? &cp->tempa : &cp->tempd;
    int *allocated = slot == 2 ? &cp->temp_in_max_length : &cp->tempa_len_max;
    if (count > (unsigned)*allocated || !*plane) {
        if (slot == 3)
            av_freep(&cp->tempd);
        av_freep(plane);
        *allocated = count;
        *plane = av_calloc(count, sizeof(double));
        if (!*plane) {
            *allocated = 0;
            return false;
        }
    } else {
        memset(*plane, 0, *allocated * sizeof(double));
    }
    return true;
}
bool vwt_clear(uint64_t job, uint64_t slot, uint64_t offset, uint64_t count)
{
    memset(vwt_plane(job, slot) + offset, 0, count * sizeof(double));
    return true;
}
bool vwt_copy(uint64_t job, uint64_t source, uint64_t from, uint64_t target, uint64_t to, uint64_t count)
{
    memmove(vwt_plane(job, target) + to, vwt_plane(job, source) + from, count * sizeof(double));
    return true;
}
bool vwt_add(uint64_t job, uint64_t source, uint64_t from, uint64_t target, uint64_t to, uint64_t count)
{
    return vive_afwtdn_add((const uint8_t *)(vwt_plane(job, source) + from), count * sizeof(double),
                           (uint8_t *)(vwt_plane(job, target) + to), count * sizeof(double), HAVE_BIGENDIAN);
}

#define VWT_RO(p,n) (const uint8_t *)(p), (n) * sizeof(double)
#define VWT_RW(p,n) (uint8_t *)(p), (n) * sizeof(double)
bool vwt_down(uint64_t job, uint64_t src, uint64_t low, uint64_t high,
              uint64_t count, uint64_t skip)
{
    AudioFWTDNContext *s = vwt_priv(job);
    ChannelParams *cp = vwt_cp(job);
    if (src == low)
        return vive_afwtdn_down_inplace(VWT_RW(vwt_plane(job, low), vwt_length(job, low)),
                                        VWT_RW(vwt_plane(job, high), count),
                                        VWT_RO(s->lp, s->wavelet_length), VWT_RO(s->hp, s->wavelet_length),
                                        VWT_RW(cp->buffer, cp->buffer_length), skip, count, HAVE_BIGENDIAN);
    return vive_afwtdn_down(VWT_RO(vwt_plane(job, src), vwt_length(job, src)),
                            VWT_RW(vwt_plane(job, low), count), VWT_RW(vwt_plane(job, high), count),
                            VWT_RO(s->lp, s->wavelet_length), VWT_RO(s->hp, s->wavelet_length),
                            VWT_RW(cp->buffer, cp->buffer_length), skip, count, HAVE_BIGENDIAN);
}
bool vwt_up(uint64_t job, uint64_t low, uint64_t high, uint64_t padding, uint64_t count,
            uint64_t target, uint64_t out_count)
{
    AudioFWTDNContext *s = vwt_priv(job);
    ChannelParams *cp = vwt_cp(job);
    return vive_afwtdn_up(VWT_RO(vwt_plane(job, low), count),
                          VWT_RO(vwt_plane(job, high) - padding, count), VWT_RW(vwt_plane(job, target), out_count),
                          VWT_RO(s->ilp, s->wavelet_length), VWT_RO(s->ihp, s->wavelet_length),
                          VWT_RW(cp->buffer, cp->buffer_length), VWT_RW(cp->buffer2, cp->buffer_length),
                          count, out_count, HAVE_BIGENDIAN);
}

#define VWT_LEVEL(name) ((double *)s->name->extended_data[ch])[level]
bool vwt_level(uint64_t job, uint64_t level, uint64_t previous_score, uint64_t *score)
{
    AudioFWTDNContext *s = vwt_priv(job);
    ChannelParams *cp = vwt_cp(job);
    int ch = vwt_job(job)->ch;
    uint64_t dev, avg, ref_dev, ref_avg;
    if (!vive_afwtdn_measure(VWT_RO(cp->output_coefs[level], cp->output_length[level]),
                             s->need_profile, s->got_profile, s->adaptive, av_double2int(s->sigma),
                             level < s->levels, previous_score, av_double2int(VWT_LEVEL(stddev)),
                             av_double2int(VWT_LEVEL(absmean)), HAVE_BIGENDIAN, &dev, &avg, &ref_dev, &ref_avg, score))
        return false;
    VWT_LEVEL(new_stddev) = av_int2double(dev);
    VWT_LEVEL(new_absmean) = av_int2double(avg);
    VWT_LEVEL(stddev) = av_int2double(ref_dev);
    VWT_LEVEL(absmean) = av_int2double(ref_avg);
    return true;
}
bool vwt_apply_level(uint64_t job, uint64_t level, uint64_t adapt)
{
    WaveletJob *packet = vwt_job(job);
    AudioFWTDNContext *s = vwt_priv(job);
    ChannelParams *cp = vwt_cp(job);
    int ch = packet->ch;
    uint64_t ref_dev, ref_avg;
    if (!vive_afwtdn_shrink(VWT_RO(cp->output_coefs[level], cp->output_length[level]),
                            VWT_RW(cp->filter_coefs[level], cp->filter_length[level]),
                            av_double2int(VWT_LEVEL(stddev)), av_double2int(VWT_LEVEL(absmean)),
                            av_double2int(VWT_LEVEL(new_stddev)), av_double2int(VWT_LEVEL(new_absmean)),
                            adapt, av_double2int(s->softness), av_double2int(packet->ctx->is_disabled ? 0. : s->percent),
                            HAVE_BIGENDIAN, &ref_dev, &ref_avg))
        return false;
    VWT_LEVEL(stddev) = av_int2double(ref_dev);
    VWT_LEVEL(absmean) = av_int2double(ref_avg);
    return true;
}
#undef VWT_LEVEL
#undef VWT_RO
#undef VWT_RW
#endif
