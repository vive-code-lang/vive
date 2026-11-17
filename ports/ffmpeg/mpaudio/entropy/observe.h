/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Test-only, inside the decoder's native translation unit. */
#include <stdio.h>

static int entropy_actual(MPADecodeContext *s, GranuleDef *g, int16_t *exp, int part)
{
#if CONFIG_LIBVIVE_MPAUDIO
    return entropy_unobserved(s, g, exp, part, 1);
#else
    return entropy_unobserved(s, g, exp, part);
#endif
}

static void entropy_record(MPADecodeContext *s, GranuleDef *g, int tag, int part, int status)
{
    static FILE *out;
    if (!out) {
        out = fopen(getenv("VIVE_MPA_ENTROPY_TRACE"), "ab");
        av_assert0(out);
    }
    int pending = s->in_gb.buffer != NULL;
    const int32_t row[] = { tag, part, status, get_bits_count(&s->gb), s->gb.size_in_bits,
        s->gb.buffer == s->last_buf, pending, pending ? get_bits_count(&s->in_gb) : 0, s->extrasize };
    av_assert0(fwrite(row, 1, sizeof(row), out) == sizeof(row));
    av_assert0(fwrite(g->sb_hybrid, 1, sizeof(g->sb_hybrid), out) == sizeof(g->sb_hybrid));
}

static void entropy_probes(MPADecodeContext *real)
{
    MPADecodeContext s = { 0 };
    GranuleDef g;
    int16_t exp[576];
    uint8_t fresh[96 + AV_INPUT_BUFFER_PADDING_SIZE];
    uint32_t random = 101;
    const int flags[] = { 0, AV_EF_BITSTREAM, AV_EF_BUFFER, AV_EF_COMPLIANT, AV_EF_AGGRESSIVE };
    /* logical bits, start, part end, extra history bytes, and three region lengths */
    const int layouts[][7] = {
        {64,0,17,0,3,4,3}, {64,0,9,0,3,4,3}, {64,0,11,0,3,4,3},
        {9,0,20,0,3,4,3}, {64,16,85,6,3,4,3}, {64,0,40,6,0,4,3},
        {11,0,34,1,3,4,3}, {64,16,75,6,130,4,154}, {64,64,-3,0,3,4,3},
        {64,2,2,0,287,0,1},
    };
    s.avctx = real->avctx;
    for (int i = 0; i < 576; ++i)
        exp[i] = 260 + i % 31;
    for (int mode = 0; mode < FF_ARRAY_ELEMS(layouts); ++mode) {
        const int *layout = layouts[mode];
        for (int book = 0; book < 32; ++book) {
            for (int i = 0; i < sizeof(s.last_buf) + sizeof(fresh); ++i) {
                random = 1664525U * random + 1013904223U;
                uint8_t byte = mode == 1 ? 0 : mode == 2 ? 255 : random >> 24;
                if (i < sizeof(s.last_buf))
                    s.last_buf[i] = byte;
                else
                    fresh[i - sizeof(s.last_buf)] = byte;
            }
            for (int f = 0; f < FF_ARRAY_ELEMS(flags); ++f) {
                memset(&g, 0, sizeof(g));
                memset(g.sb_hybrid, 0x44, sizeof(g.sb_hybrid));
                g.table_select[0] = book;
                g.table_select[1] = (book + 1) & 31;
                g.table_select[2] = (int[]){0, 4, 14}[book % 3];
                memcpy(g.region_size, layout + 4, sizeof(g.region_size));
                g.count1table_select = book & 1;
                s.err_recognition = flags[f];
                s.extrasize = layout[3];
                av_assert0(init_get_bits(&s.gb, s.last_buf, layout[0]) == 0);
                skip_bits_long(&s.gb, layout[1]);
                s.in_gb.buffer = NULL;
                if (s.extrasize) {
                    av_assert0(init_get_bits8(&s.in_gb, fresh, 23) == 0);
                    skip_bits_long(&s.in_gb, 8);
                }
                int rc = entropy_actual(&s, &g, exp, layout[2]);
                entropy_record(&s, &g, 1 + (mode * 32 + book) * 5 + f, layout[2], rc);
            }
        }
    }
#if CONFIG_LIBVIVE_MPAUDIO && !USE_FLOATS
    /* The first book-1 (+1,+1) takes five bits; the other 287 pairs use none. */
    memset(&g, 0, sizeof(g));
    memset(g.sb_hybrid, 0x44, sizeof(g.sb_hybrid));
    memset(s.last_buf, 0, sizeof(s.last_buf));
    av_assert0(init_get_bits(&s.gb, s.last_buf, 64) == 0);
    s.in_gb.buffer = NULL;
    s.extrasize = s.err_recognition = 0;
    g.table_select[0] = 1;
    g.region_size[0] = 1;
    g.region_size[1] = 287;
    exp[0] = 512;
    av_assert0(entropy_actual(&s, &g, exp, 60) == AVERROR_INVALIDDATA);
    av_assert0(get_bits_count(&s.gb) == 5);
    for (int i = 0; i < 576; ++i)
        av_assert0(g.sb_hybrid[i] == 0x44444444);
#endif
}

#if CONFIG_LIBVIVE_MPAUDIO
static int huffman_decode(MPADecodeContext *s, GranuleDef *g, int16_t *exp, int part, int use_vive)
#else
static int huffman_decode(MPADecodeContext *s, GranuleDef *g, int16_t *exp, int part)
#endif
{
    static int injected;
    if (!injected && getenv("VIVE_MPA_ENTROPY_PROBES")) {
        injected = 1;
        entropy_probes(s);
    }
    int rc = entropy_actual(s, g, exp, part);
    entropy_record(s, g, 0, part, rc);
    return rc;
}
