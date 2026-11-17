/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in both native MPEG audio specializations after their numeric workers. */
#include "vive_mpa_entropy.h"

typedef struct MpaEntropyJob {
    ViveMpaEntropyHost host;
    MPADecodeContext *s;
    GranuleDef *g;
    int16_t *exponents;
} MpaEntropyJob;

static int entropy_seek(ViveMpaEntropyHost *host, int target)
{
    GetBitContext *gb = &((MpaEntropyJob *)host)->s->gb;
    skip_bits_long(gb, target - get_bits_count(gb));
    return get_bits_count(gb);
}

static void entropy_switch(ViveMpaEntropyHost *host, int *pos, int *end, int *whole)
{
    switch_buffer(((MpaEntropyJob *)host)->s, pos, end, whole);
}

static void entropy_overread(ViveMpaEntropyHost *host, int delta, int end, int whole)
{
    av_log(((MpaEntropyJob *)host)->s->avctx, AV_LOG_INFO,
           "overread, skip %d enddists: %d %d\n", delta, end, whole);
}

static void entropy_leftover(ViveMpaEntropyHost *host, int bits)
{
    av_log(((MpaEntropyJob *)host)->s->avctx, AV_LOG_ERROR, "bits_left=%d\n", bits);
}

static void entropy_trace(ViveMpaEntropyHost *host, unsigned book, unsigned region_end,
                          unsigned count, unsigned offset, uint32_t symbol)
{
#ifdef DEBUG
    MpaEntropyJob *job = (MpaEntropyJob *)host;
    if (book < 32) {
        int region = region_end / 3 - 1;
        ff_dlog(job->s->avctx, "region=%d n=%d y=%d exp=%d\n", region,
                job->g->region_size[region] - (int)count, (int)symbol, job->exponents[offset]);
    } else {
        ff_dlog(job->s->avctx, "t=%d code=%d\n", (int)book - 32, (int)symbol);
    }
#endif
}

static int entropy_requant(ViveMpaEntropyHost *host, const uint8_t *quant, int pairs)
{
    MpaEntropyJob *job = (MpaEntropyJob *)host;
    return vive_mp3_requant(job->g, quant, job->exponents, pairs);
}

static int huffman_decode(MPADecodeContext *s, GranuleDef *g, int16_t *exponents,
                          int end_pos2, int use_vive)
{
    static const ViveMpaEntropyOps ops = {
        entropy_seek, entropy_switch, entropy_overread, entropy_leftover, entropy_trace, entropy_requant,
    };
    MpaEntropyJob job = { { &ops }, s, g, exponents };
    uint8_t quant[576 * 2], regions[3 * 3];
    uint64_t status, flags = (uint32_t)s->err_recognition;
#ifdef DEBUG
    flags |= UINT64_C(1) << 32;
#endif
    const int pending = s->in_gb.buffer != NULL;
    size_t fresh_bytes = pending ? get_bits_bytesize(&s->in_gb, 1) + AV_INPUT_BUFFER_PADDING_SIZE : 0;
    for (int r = 0; r < 3; ++r) {
        AV_WL16(regions + 3 * r, g->region_size[r]);
        regions[3 * r + 2] = g->table_select[r];
    }
    if (!vive_mpa_entropy_granule((uintptr_t)&job, s->gb.buffer, vive_mpa_reader_storage(s),
                                  s->in_gb.buffer, fresh_bytes, regions, sizeof(regions),
                                  quant, sizeof(quant), get_bits_count(&s->gb), end_pos2,
                                  s->gb.size_in_bits, pending ? s->in_gb.size_in_bits : 0,
                                  s->extrasize, pending, UNCHECKED_BITSTREAM_READER,
                                  g->count1table_select, flags, &status))
        return AVERROR_EXTERNAL;
    if (status == 1)
        return AVERROR_INVALIDDATA;
    if (status == 2)
        return AVERROR_EXTERNAL;
    return (int)status;
}
