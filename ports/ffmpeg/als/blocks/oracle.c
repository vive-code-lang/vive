/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Exercise private functions from the unmodified, pinned FFmpeg source.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/alsdec.c"
#include "als_block_exports.h"

bool ff_vive_als_block_diagnostic(uint64_t ctx, uint64_t event, uint64_t arg)
{
    fprintf(stderr, "unexpected diagnostic %"PRIu64"\n", event);
    return false;
}

static uint32_t random_state = 1;
static uint32_t rand32(void)
{
    random_state = random_state * 1664525U + 1013904223U;
    return random_state;
}

static int geometry(void)
{
    for (int i = 0; i < 2048; i++) {
        ALSDecContext als = {0};
        uint8_t src[4 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        unsigned int sizes[32], checked[32];
        uint32_t tree = 0;
        uint64_t pos, info, count;
        AV_WB32(src, rand32());
        als.sconf.frame_length = 16 + (rand32() % 66000);
        als.cur_frame_length = i & 1 ? rand32() % als.sconf.frame_length : (unsigned)als.sconf.frame_length;
        als.sconf.block_switching = i % 4;
        init_get_bits8(&als.gb, src, 4);
        get_block_sizes(&als, sizes, &tree);
        if (!vive_als_block_sizes(src, sizeof(src), 0, 32, als.sconf.block_switching,
                                  als.sconf.frame_length, als.cur_frame_length, 0,
                                  (uint8_t *)checked, sizeof(checked), HAVE_BIGENDIAN,
                                  &pos, &info, &count) ||
            pos != get_bits_count(&als.gb) || info != tree || count != als.num_blocks ||
            memcmp(sizes, checked, count * sizeof(*sizes))) {
            fprintf(stderr, "partition %d differs\n", i);
            return 1;
        }
    }
    return 0;
}

/* Float32 codes its first random-access predictor sample in the 24-bit
 * integer domain. A 28-bit Rice parameter consumes the following residual. */
static int float_warmup(void)
{
    const uint8_t src[9 + AV_INPUT_BUFFER_PADDING_SIZE] = {
        0x86, 0x10, 0x80, 0x00, 0x09, 0xc0, 0x56, 0x97, 0xd8
    };
    const int32_t expected[] = { 0, -8, -5, -2, 1, 4, 7, 10 };
    uint8_t cfg[52] = {0}, state[48] = {0}, temp[128];
    int32_t quant, raw[8];
    uint64_t next, reason;
    AV_WL32(cfg + 0, 3);   /* resolution code */
    AV_WL32(cfg + 4, 1);   /* floating-point */
    AV_WL32(cfg + 8, 32);  /* output precision */
    AV_WL32(cfg + 16, 3);  /* seven-bit PARCOR codes */
    AV_WL32(cfg + 24, 1);  /* prediction order */
    AV_WL32(cfg + 40, 31); /* maximum progressive Rice parameter */
    if (vive_als_block_read(0, src, sizeof(src), 0, 70, cfg, sizeof(cfg),
                            state, sizeof(state), (uint8_t *)&quant, sizeof(quant),
                            (uint8_t *)raw, sizeof(raw), temp, sizeof(temp), NULL, 0, NULL, 0,
                            8, 1, 0, HAVE_BIGENDIAN, &next, &reason)
        && !reason && next == 70 && !memcmp(raw, expected, sizeof(raw)))
        return 0;
    fprintf(stderr, "float32 progressive warm-up differs\n");
    return 1;
}

/* Preserve the full raw prefix, the synthesized channel and predictor rows.
 * Both stereo roles use actual contiguous native planes, as in the decoder.
 */
static int prediction(int number, int order, unsigned bits)
{
    enum { N = 71, MAX = 1023 };
    static int32_t stock[2][MAX + N], checked[2][MAX + N];
    int32_t par[MAX], direct[MAX], alt_direct[MAX], reverse[MAX], prev[MAX], alt_prev[MAX];
    uint8_t state[48], cfg[52] = {0};
    unsigned shift = bits & 3, opt = order;
    int js = (bits >> 2) & 1, random = (bits >> 3) & 1, use_ltp = (bits >> 4) & 1;
    int role = (bits >> 5) % 3, cn = role == 2, constant = (bits >> 7) & 1;
    int save = (js && role) || shift;
    int lag = FFMAX(4, order + 1) + 3, gain[] = {-16, 8, 64, -24, 16};
    ALSDecContext als = {0};
    ALSBlockData bd = {.block_length = N, .ra_block = random, .const_block = &constant,
                       .js_blocks = js, .shift_lsbs = &shift, .opt_order = &opt,
                       .store_prev_samples = &save, .use_ltp = &use_ltp, .ltp_lag = &lag,
                       .ltp_gain = gain, .quant_cof = par, .lpc_cof = direct,
                       .raw_samples = stock[cn] + order, .prev_raw_samples = prev,
                       .raw_other = role ? stock[!cn] + order : NULL};
    als.sconf.max_order = order;
    als.lpc_cof_reversed_buffer = reverse;
    for (int c = 0; c < 2; c++)
        for (int i = 0; i < order + N; i++)
            stock[c][i] = checked[c][i] = rand32();
    for (int i = 0; i < order; i++) {
        par[i] = (int32_t)rand32() >> (i ? 14 : 12);
        direct[i] = alt_direct[i] = rand32();
        prev[i] = alt_prev[i] = rand32();
    }
    uint32_t fields[] = {constant, js, shift, opt, save, use_ltp, lag, gain[0], gain[1], gain[2], gain[3], gain[4]};
    for (int i = 0; i < 12; i++)
        AV_WL32(state + i * 4, fields[i]);
    AV_WL32(cfg + 24, order);
    if (decode_block(&als, &bd) < 0 ||
        !vive_als_restore(cfg, sizeof(cfg), state, sizeof(state), (uint8_t *)checked[cn], 4 * (order + N),
                          role ? (const uint8_t *)checked[!cn] : NULL, role ? 4 * (order + N) : 0,
                          (const uint8_t *)par, 4 * order, (uint8_t *)alt_direct, 4 * order,
                          (uint8_t *)alt_prev, 4 * order, N, random, role, HAVE_BIGENDIAN) ||
        memcmp(stock[cn], checked[cn], 4 * (order + N)) || memcmp(prev, alt_prev, 4 * order) ||
        memcmp(direct, alt_direct, 4 * order)) {
        fprintf(stderr, "prediction %d order %d flags %u differs\n", number, order, bits);
        return 1;
    }
    return 0;
}

int main(void)
{
    static const int orders[] = {0, 1, 2, 4, 7, 16, 31, 1023};
    int count = 0;
    if (geometry() || float_warmup())
        return 1;
    for (int size = 0; size < FF_ARRAY_ELEMS(orders); size++)
        for (unsigned bits = 0; bits < 192; bits += (orders[size] > 128 ? 13 : 1))
            if (prediction(++count, orders[size], bits))
                return 1;
    printf("matched 2048 partition trees and %d coefficient, history, shift and stereo reconstructions\n", count);
    return 0;
}
