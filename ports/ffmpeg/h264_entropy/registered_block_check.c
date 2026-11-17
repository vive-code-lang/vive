/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Compare both implementations in one configured, unmodified FFmpeg build. */
#include "libavcodec/h264_cavlc.c"
#include "vive_h264_entropy_adapter.h"
#include <stdio.h>

static H264Context h;
static H264SliceContext slices[2];
static int32_t dst[2][128];
static uint32_t factors[128], seed = 2345321;
static uint8_t input[256], scan[1024];
static struct Observation {
    GetBitContext gb;
    H264SliceContext *sl;
    char log[256];
    int used, n;
} *record;

static uint32_t random_word(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static void record_log(void *ctx, int level, const char *format, va_list args)
{
    struct Observation *o = record;
    if (!o) return;
    int size = sizeof(o->log) - o->used;
    int prefix = snprintf(o->log + o->used, size, "%d:%d:%u ", level, get_bits_count(&o->gb),
                          o->sl->non_zero_count_cache[scan8[o->n]]);
    int count = vsnprintf(o->log + o->used + prefix, size - prefix, format, args);
    if (prefix + count >= size) abort();
    o->used += prefix + count;
}

int main(void)
{
    int outcomes[5] = {0}, partial = 0, overreads = 0;
    ff_h264_decode_init_vlc();
    av_log_set_callback(record_log);
    av_log_set_level(AV_LOG_TRACE);
    for (int i = 0; i < 96000; ++i) {
        int maximum = (int[]){4, 8, 15, 16}[i & 3];
        int wide = i >> 2 & 1, raw = maximum <= 8 || (maximum == 16 && (i & 8));
        int capacity = maximum <= 8 ? maximum * 16 : maximum == 16 && !raw && (i & 16) ? 64 : 16;
        int n = raw ? maximum <= 8 ? CHROMA_DC_BLOCK_INDEX + (i >> 6 & 1) :
                                    LUMA_DC_BLOCK_INDEX + (i / 17 % 3) : (int)(random_word() % 48);
        int start = i >> 6 & 7, bits = i % 257;
        const uint32_t *qmul = raw ? NULL : factors;
        for (size_t j = 0; j < sizeof(input); j++) input[j] = random_word();
        if (i % 7 == 0) memset(input, 0, 5 + i % 12);
        if (i % 7 == 1) memset(input + 2, 0, 14);
        if (i % 7 == 2) memset(input, 0xff, i % 6);
        for (size_t j = 0; j < sizeof(scan); j++) scan[j] = random_word() % capacity;
        for (int j = 0; j < 128; j++) {
            factors[j] = random_word();
            dst[0][j] = dst[1][j] = (int32_t)0xba71c129;
        }
        int origin = sizeof(scan)/2;
        struct Observation observations[2] = {0};
        h.pixel_shift = wide;
        for (int k = 0; k < (int)sizeof(slices[0].non_zero_count_cache); k++) {
            uint8_t x = random_word() % 17;
            if (i % 11 == 0) x = 64;
            if (i % 7 == 0) x = 8;
            slices[0].non_zero_count_cache[k] = slices[1].non_zero_count_cache[k] = x;
        }
        int status[2], bit[2];
        for (int k = 0; k < 2; k++) {
            H264SliceContext *sl = &slices[k];
            record = &observations[k];
            record->sl = sl;
            record->n = n;
            sl->mb_x = 7;
            sl->mb_y = 19;
            init_get_bits(&record->gb, input, bits);
            skip_bits_long(&record->gb, start);
            int16_t *block = (int16_t *)dst[k];
            if (!k) {
                status[k] = decode_residual(&h, sl, &record->gb, block, n, scan + origin, qmul, maximum);
            } else {
                FFViveCavlcBlock b = { &h, sl, &record->gb, n };
                FFViveH26xBits src = ff_vive_h26x_bits(&record->gb);
                src.bytes = sizeof(input);
                status[k] = ff_vive_decode_cavlc_block(&b, src, block, scan, sizeof(scan), origin,
                                                       qmul, maximum, capacity);
            }
            bit[k] = get_bits_count(&record->gb);
        }
        if (status[0] != status[1] || bit[0] != bit[1] ||
            strcmp(observations[0].log, observations[1].log) ||
            memcmp(slices[0].non_zero_count_cache, slices[1].non_zero_count_cache,
                   sizeof(slices[0].non_zero_count_cache)) || memcmp(dst[0], dst[1], sizeof(dst[0]))) {
            fprintf(stderr, "case %d max %d index %d wide %d start %d declared %d bytes ", i, maximum,n,wide,start,bits);
            for (int j = 0; j < 24; j++) fprintf(stderr, "%02x", input[j]);
            fprintf(stderr, "\nstock status %d bit %d nnz %u log %s\nchecked status %d bit %d nnz %u log %s\n",
                    status[0],bit[0],slices[0].non_zero_count_cache[scan8[n]],observations[0].log,
                    status[1],bit[1],slices[1].non_zero_count_cache[scan8[n]],observations[1].log);
            for (int j = 0; j < 128; j++) if (dst[0][j] != dst[1][j])
                fprintf(stderr, "word %d upstream %08x Surface %08x\n", j, dst[0][j], dst[1][j]);
            return 1;
        }
        const char *log = observations[0].log;
        int outcome = !status[0] ? 0 : strstr(log, "total_coeff=") ? 1 :
                      strstr(log, "negative number") ? 4 : status[0] == -1 ? 2 : 3;
        outcomes[outcome]++;
        overreads += bit[0] > bits;
        if (status[0]) for (int j = 0; j < 128; j++)
            if (dst[0][j] != (int32_t)0xba71c129) { partial++; break; }
    }
    printf("matched 96000 blocks, %d accepted, %d bad tokens, %d first and %d later invalid level"
           " prefixes, %d negative zero counts, %d partial writes on rejection, "
           "%d operations past the declared bit length\n", outcomes[0], outcomes[1],
           outcomes[2], outcomes[3], outcomes[4], partial, overreads);
    for (int i = 0; i < 5; ++i) if (!outcomes[i]) return 1;
    return !partial || !overreads;
}
