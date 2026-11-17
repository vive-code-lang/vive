/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Each numeric decoder supplies its typed granules, bitreaders and overlap buffers. */
#include "vive_mpa_history.h"

typedef struct MpaHistoryJob {
    ViveMpaHistoryHost host;
    MPADecodeContext *s;
    int checked;
} MpaHistoryJob;

static MPADecodeContext *history_ctx(ViveMpaHistoryHost *host)
{
    return ((MpaHistoryJob *)host)->s;
}

static void history_remember(ViveMpaHistoryHost *host, unsigned saved, unsigned extra)
{
    MPADecodeContext *s = history_ctx(host);
    s->extrasize = extra;
    s->in_gb = s->gb;
    init_get_bits(&s->gb, s->last_buf, (saved + extra) * 8);
    s->last_buf_size = saved * 8;
}

static void history_adu(ViveMpaHistoryHost *host)
{
    history_ctx(host)->extrasize = 0;
}

static unsigned history_part(ViveMpaHistoryHost *host, unsigned ch, unsigned gr)
{
    return history_ctx(host)->granules[ch][gr].part2_3_length;
}

static int history_conceal(ViveMpaHistoryHost *host, unsigned ch, unsigned gr, unsigned consumed)
{
    MpaHistoryJob *job = (MpaHistoryJob *)host;
    MPADecodeContext *s = job->s;
    GranuleDef *g = &s->granules[ch][gr];
    INTFLOAT *out = &s->sb_samples[ch][18 * gr][0];
    s->last_buf_size = consumed;
    memset(g->sb_hybrid, 0, sizeof(g->sb_hybrid));
#if !USE_FLOATS
    if (job->checked)
        return vive_mp3_imdct(g, out, s->mdct_buf[ch]);
#endif
    compute_imdct(s, g, out, s->mdct_buf[ch]);
    return 0;
}

static void history_promote(ViveMpaHistoryHost *host)
{
    MPADecodeContext *s = history_ctx(host);
    s->gb = s->in_gb;
    s->in_gb.buffer = NULL;
    s->extrasize = 0;
}

static int history_seek(ViveMpaHistoryHost *host, int delta)
{
    GetBitContext *gb = &history_ctx(host)->gb;
    skip_bits_long(gb, delta);
    return get_bits_count(gb);
}

static void history_align(ViveMpaHistoryHost *host, int *pos, int *left)
{
    GetBitContext *gb = &history_ctx(host)->gb;
    align_get_bits(gb);
    *pos = get_bits_count(gb) >> 3;
    *left = get_bits_left(gb);
}

static void history_keep(ViveMpaHistoryHost *host, unsigned count)
{
    history_ctx(host)->last_buf_size = count;
}

static void history_report(ViveMpaHistoryHost *host, bool old, int count)
{
    av_log(history_ctx(host)->avctx, AV_LOG_ERROR,
           old ? "invalid old backstep %d\n" : "invalid new backstep %d\n", count);
}

static const ViveMpaHistoryOps history_ops = {
    history_remember, history_adu, history_part, history_conceal, history_promote,
    history_seek, history_align, history_keep, history_report,
};

static int history_begin(MPADecodeContext *s, int back, int granules, int checked, int *first)
{
    MpaHistoryJob job = { { &history_ops }, s, checked };
    uint64_t status, start;
    if (!vive_mpa_history_begin((uintptr_t)&job, s->gb.buffer, s->gb.size_in_bits / 8,
                                s->last_buf, sizeof(s->last_buf), get_bits_count(&s->gb),
                                s->last_buf_size, s->extrasize, back, granules, s->nb_channels,
                                s->adu_mode, &status, &start))
        return AVERROR_EXTERNAL;
    *first = start;
    return (int)status;
}

static void switch_buffer(MPADecodeContext *s, int *pos, int *end, int *whole)
{
    MpaHistoryJob job = { { &history_ops }, s, 0 };
    uint64_t next, limit, finish;
    av_assert0(vive_mpa_history_switch((uintptr_t)&job, !!s->in_gb.buffer,
                                       s->gb.size_in_bits, s->extrasize, *pos, *end, *whole,
                                       &next, &limit, &finish));
    *pos = (int)next;
    *end = (int)limit;
    *whole = (int)finish;
}

static int history_finish(MPADecodeContext *s, const uint8_t *payload, int size, int frames)
{
    MpaHistoryJob job = { { &history_ops }, s, 0 };
    return vive_mpa_history_finish((uintptr_t)&job, payload, size, s->last_buf, sizeof(s->last_buf),
                                   !!s->in_gb.buffer, s->extrasize, frames < 0)
        ? 0 : AVERROR_EXTERNAL;
}
