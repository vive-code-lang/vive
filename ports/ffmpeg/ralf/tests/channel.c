/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Drive stock's private decode_channel and apply_lpc with the checked
 * decoder's complete public code space, including misaligned and short input.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdbool.h>
#include <string.h>
#include "libavcodec/ralf.c"
#include "ralf_exports.h"

bool vive_ralf_channel_probe(const uint8_t *, size_t, uint64_t, uint64_t,
                             const uint8_t *, size_t, const uint8_t *, size_t,
                             uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *, uint64_t *);

static uint8_t directory[3 * 253 * 8], cells[554956 * 4];
static uint32_t random_state = 17;
static uint32_t next_word(void)
{
    random_state = random_state * 1664525 + 1013904223;
    return random_state;
}

static int code_length(const uint8_t *lengths, unsigned symbol)
{
    return 1 + (symbol & 1 ? lengths[symbol / 2] & 15 : lengths[symbol / 2] >> 4);
}

static void bits(uint8_t *src, int *pos, uint32_t value, int width)
{
    for (int bit = width - 1; bit >= 0; bit--, (*pos)++) {
        uint8_t mask = 1 << (7 - (*pos & 7));
        if (value >> bit & 1)
            src[*pos >> 3] |= mask;
        else
            src[*pos >> 3] &= ~mask;
    }
}

static void symbol(uint8_t *src, int *pos, const uint8_t *lengths, int n, int target)
{
    const int width = code_length(lengths, target);
    int counts[17] = {0};
    int code = 0;
    for (int i = 0; i < n; i++)
        counts[code_length(lengths, i)]++;
    for (int i = 1; i < width; i++)
        code = 2 * (code + counts[i]);
    for (int i = 0; i < target; i++)
        code += code_length(lengths, i) == width;
    bits(src, pos, code, width);
}

static int compare(RALFContext *s, int mode, int filter, int residual, int run)
{
    uint8_t src[4096 + AV_INPUT_BUFFER_PADDING_SIZE], coeff[64 * 4], audio[96 * 4];
    const int depth = 16 + (run & 1), count = 2 + 2 * (next_word() % 47);
    const int start = (run + filter + mode) & 7;
    uint64_t next = 0, bias = 0;
    GetBitContext gb;
    int pos = start;
    for (int i = 0; i < 4096; i += 4)
        AV_WL32(src + i, next_word());
    memset(src + 4096, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    symbol(src, &pos, filter_param_def[mode], FILTERPARAM_ELEMENTS, filter);
    if (residual >= 0) {
        symbol(src, &pos, bias_def[mode], BIAS_ELEMENTS, 127);
        bits(src, &pos, 0, 4);
        symbol(src, &pos, coding_mode_def[mode], CODING_MODE_ELEMENTS, residual);
    }
    const int limit = (run & 2) ? pos + (next_word() % 25) : 4096 * 8;
    if (init_get_bits(&gb, src, limit) < 0)
        return 1;
    skip_bits_long(&gb, start);
    if (decode_channel(s, &gb, 0, count, mode, depth) < 0)
        return 1;
    if (s->filter_params > 1 && s->filter_params != FILTER_RAW) {
        s->filter_bits += 3;
        apply_lpc(s, 0, count, depth);
    }
    if (!vive_ralf_channel_probe(src, sizeof(src), start, limit, directory, sizeof(directory), cells,
                                 sizeof(cells), coeff, sizeof(coeff), audio, sizeof(audio), mode, count,
                                 depth, &next, &bias) || next != get_bits_count(&gb) || bias != s->bias[0]) {
        fprintf(stderr, "header mismatch mode=%d filter=%d residual=%d run=%d pos=%d/%"PRIu64
                        " bias=%u/%"PRIu64"\n", mode, filter, residual, run, get_bits_count(&gb),
                next, s->bias[0], bias);
        return 1;
    }
    for (int i = 0; i < count; i++) {
        uint32_t got = AV_RL32(audio + 4 * i);
        if ((uint32_t)s->channel_data[0][i] != got) {
            fprintf(stderr, "PCM mismatch mode=%d filter=%d residual=%d run=%d i=%d %08x/%08x\n",
                    mode, filter, residual, run, i, (uint32_t)s->channel_data[0][i], got);
            return 1;
        }
    }
    return 0;
}

int main(void)
{
    static RALFContext s;
    uint8_t extra[24] = "LSD:", ranks[34], records[644 * 4];
    AVCodecContext ctx = { .priv_data = &s, .extradata = extra, .extradata_size = sizeof(extra) };
    AV_WB16(extra + 4, 0x103);
    AV_WB16(extra + 8, 2);
    AV_WB32(extra + 12, 44100);
    AV_WB32(extra + 16, 4096);
    if (decode_init(&ctx) < 0)
        return 1;
    uint64_t used;
    if (!vive_ralf_build(directory, sizeof(directory), cells, sizeof(cells), ranks, sizeof(ranks),
                         records, sizeof(records), &used))
        return 1;
    int rows = 0;
    for (int mode = 0; mode < 3; mode++) {
        for (int filter = 0; filter < FILTERPARAM_ELEMENTS; filter++)
            for (int run = 0; run < 4; run++, rows++)
                if (compare(&s, mode, filter, -1, run)) return 1;
        for (int residual = 0; residual < CODING_MODE_ELEMENTS; residual++)
            for (int run = 0; run < 4; run++, rows++)
                if (compare(&s, mode, 1, residual, run)) return 1;
    }
    decode_close(&ctx);
    printf("%d channel cases match PCM, bias, and final bit position across all filter and residual modes\n", rows);
    return 0;
}
