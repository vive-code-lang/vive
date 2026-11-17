/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile against an unmodified FFmpeg tree. Both paths use its real
 * Golomb readers, PPS state, weight-table parser and log callback. */
#include "libavcodec/h264_parser.c"
#define scan_mmco_reset checked_scan_mmco_reset
#include "avc_mmco_adapter.h"
#undef scan_mmco_reset

static unsigned cases, seed = 0xa817e5dfU;
static char messages[4096];
static size_t used;

static void capture(void *ctx, int level, const char *format, va_list args)
{
    int count = vsnprintf(messages + used, sizeof(messages) - used, format, args);
    if (count > 0)
        used = FFMIN(used + count, sizeof(messages) - 1);
}

static unsigned draw(void)
{
    return seed = seed * 1664525 + 1013904223;
}

static void compare(const uint8_t *data, int size, int start, PPS *pps, SPS *sps,
                    int kind, int structure, int expected)
{
    AVCodecParserContext parser = { .pict_type = kind };
    H264ParseContext p = { .picture_structure = structure };
    GetBitContext a, b;
    char reference[sizeof(messages)];
    int stock, checked;
    p.ps.pps = pps;
    p.ps.sps = sps;
    parser.priv_data = &p;
    if (init_get_bits(&a, data, size) < 0)
        abort();
    skip_bits_long(&a, start);
    b = a;
    messages[used = 0] = 0;
    stock = scan_mmco_reset(&parser, &a, NULL);
    memcpy(reference, messages, used + 1);
    messages[used = 0] = 0;
    checked = checked_scan_mmco_reset(&parser, &b, NULL);
    if (stock != checked || get_bits_count(&a) != get_bits_count(&b) ||
        strcmp(reference, messages) || (expected != -1 && stock != expected)) {
        fprintf(stderr, "case %u kind %d: stock %d at %d, Surface %d at %d, expected %d\n%s%s",
                cases, kind, stock, get_bits_count(&a), checked, get_bits_count(&b),
                expected, reference, messages);
        exit(1);
    }
    cases++;
}

typedef struct Code {
    uint8_t data[4096];
    int n;
} Code;

static void bit(Code *s, unsigned b)
{
    s->data[s->n >> 3] |= (b & 1) << (7 - (s->n & 7));
    s->n++;
}

static void ue(Code *s, unsigned x)
{
    unsigned code = x + 1, leading = av_log2(code);
    for (unsigned i = 0; i < leading; i++)
        bit(s, 0);
    for (int i = leading; i >= 0; i--)
        bit(s, code >> i);
}

int main(void)
{
    PPS pps = { .ref_count = { 1, 1 } };
    SPS sps = { .chroma_format_idc = 1 };
    av_log_set_callback(capture);
    for (int ending = 0; ending < 9; ending++) {
        Code s = { 0 };
        bit(&s, 1);                      /* adaptive reference marking */
        for (int op = 1; op <= 6; op++) {
            if (op == 5)
                continue;
            ue(&s, op);
            if (op == 1 || op == 3)
                ue(&s, 27);
            if (op != 1)
                ue(&s, 7);
        }
        if (ending < 8)
            ue(&s, ending);
        compare(s.data, s.n, 0, &pps, &sps, AV_PICTURE_TYPE_I, PICT_FRAME,
                ending == 0 ? 0 : ending == 5 ? 1 : AVERROR_INVALIDDATA);
    }
    Code capped = { 0 };
    bit(&capped, 1);
    for (int i = 0; i < H264_MAX_MMCO_COUNT; i++) {
        ue(&capped, 1);
        ue(&capped, 0);
    }
    ue(&capped, 5);
    compare(capped.data, capped.n, 0, &pps, &sps, AV_PICTURE_TYPE_I, PICT_FRAME, 0);

    for (int i = 0; i < 30000; i++) {
        Code s = { 0 };
        unsigned control = draw();
        int size = draw() >> 23;
        for (int j = 0; j < (size + 7) / 8; j++)
            s.data[j] = draw() >> 24;
        pps.ref_count[0] = 1 + ((control >> 18) & 31);
        pps.ref_count[1] = 1 + ((control >> 23) & 31);
        pps.redundant_pic_cnt_present = control & 1;
        pps.weighted_pred = control >> 1 & 1;
        pps.weighted_bipred_idc = control >> 2 & 3;
        sps.chroma_format_idc = control >> 14 & 3;
        compare(s.data, size, FFMIN(size, control >> 8 & 7), &pps, &sps,
                1 + (int)((control >> 4) % 3), 1 + (int)((control >> 11) % 3), -1);
    }
    printf("%u MMCO scans matched stock status, bit cursor and diagnostics\n", cases);
    return 0;
}
