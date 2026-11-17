/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tx_maps_vive.h"

static enum FFTXMapDirection requested_map(const FFTXCodeletOptions *opts)
{
    return opts ? opts->map_dir : FF_TX_MAP_GATHER;
}

int ff_tx_gen_pfa_input_map(AVTXContext *s, FFTXCodeletOptions *opts, int n, int m)
{
    size_t bytes = sizeof(*s->map) * s->len;
    if (!(s->map = av_malloc(bytes))) return AVERROR(ENOMEM);
    enum FFTXMapDirection dir = requested_map(opts);
    av_assert0(vive_tx_map_pfa((uint8_t *)s->map, bytes, s->len, n, m, s->inv,
                              dir == FF_TX_MAP_SCATTER, HAVE_BIGENDIAN));
    s->map_dir = dir;
    return 0;
}

int ff_tx_gen_compound_mapping(AVTXContext *s, FFTXCodeletOptions *opts,
                               int inv, int n, int m)
{
    uint64_t mi, ni;
    if (!vive_tx_map_factors(n, m, &mi, &ni)) return AVERROR(EINVAL);
    size_t bytes = sizeof(*s->map) * 2 * n * m;
    if (!(s->map = av_malloc(bytes))) return AVERROR(ENOMEM);
    enum FFTXMapDirection dir = requested_map(opts);
    av_assert0(vive_tx_map_compound((uint8_t *)s->map, bytes, n, m, mi, ni, inv,
                                   dir == FF_TX_MAP_SCATTER, HAVE_BIGENDIAN));
    s->map_dir = dir;
    return 0;
}

int ff_tx_gen_ptwo_revtab(AVTXContext *s, FFTXCodeletOptions *opts)
{
    size_t bytes = sizeof(*s->map) * s->len;
    if (!(s->map = av_malloc(bytes))) return AVERROR(ENOMEM);
    enum FFTXMapDirection dir = requested_map(opts);
    av_assert0(vive_tx_map_radix((uint8_t *)s->map, bytes, s->len, s->inv,
                                dir == FF_TX_MAP_SCATTER, HAVE_BIGENDIAN));
    s->map_dir = dir;
    return 0;
}

int ff_tx_gen_inplace_map(AVTXContext *s, int len)
{
    if (!s->sub || !s->sub->map) return AVERROR(EINVAL);
    size_t bytes = sizeof(*s->map) * len;
    if (!(s->map = av_mallocz(bytes))) return AVERROR(ENOMEM);
    av_assert0(vive_tx_map_inplace((const uint8_t *)s->sub->map, sizeof(*s->map) * s->len,
                                  (uint8_t *)s->map, bytes, s->len, HAVE_BIGENDIAN));
    return 0;
}

int ff_tx_gen_split_radix_parity_revtab(AVTXContext *s, int len, int inv, FFTXCodeletOptions *opts,
                                        int basis, int dual_stride)
{
    if (len < (basis >> 1)) return AVERROR(EINVAL);
    size_t bytes = sizeof(*s->map) * len;
    if (!(s->map = av_mallocz(bytes))) return AVERROR(ENOMEM);
    enum FFTXMapDirection dir = requested_map(opts);
    av_assert0(vive_tx_map_parity((uint8_t *)s->map, bytes, len, inv, basis, dual_stride,
                                 dir == FF_TX_MAP_GATHER, HAVE_BIGENDIAN));
    s->map_dir = dir;
    return 0;
}

int ff_tx_gen_default_map(AVTXContext *s, FFTXCodeletOptions *opts)
{
    size_t bytes = sizeof(*s->map) * s->len;
    if (!(s->map = av_malloc(bytes))) return AVERROR(ENOMEM);
    av_assert0(vive_tx_map_identity_or_reverse((uint8_t *)s->map, bytes, s->len, s->inv,
                                              HAVE_BIGENDIAN));
    s->map_dir = FF_TX_MAP_GATHER;
    return 0;
}
