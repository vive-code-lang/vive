/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/golomb.h"
#include "libavutil/mem.h"

static unsigned attempt, refuse_at;
static void *reserve_table(size_t n, size_t size)
{
    return ++attempt == refuse_at ? NULL : av_calloc(n, size);
}
#define av_malloc_array reserve_table
#include "stock_points.inc"
#include "header_adapter.h"
#undef av_malloc_array

static uint32_t next(uint32_t *seed)
{
    return *seed = *seed * 1664525U + 1013904223U;
}

static void bits(uint8_t *dst, int *pos, uint64_t value, unsigned width)
{
    while (width--) {
        dst[*pos >> 3] |= ((value >> width) & 1) << (7 - (*pos & 7));
        (*pos)++;
    }
}

static void ue(uint8_t *dst, int *pos, uint32_t value)
{
    uint64_t encoded = 1ULL + value;
    int width = 0;
    for (uint64_t k = encoded; k; k >>= 1)
        width++;
    *pos += width - 1;
    bits(dst, pos, encoded, width);
}

static int headers(void)
{
    HEVCContext *s = av_mallocz(sizeof(*s));
    for (unsigned i = 0; i < 2000; i++) {
        uint8_t bytes[512 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        uint32_t seed = i + 1, count = i % 19, width = i / 19 % 36;
        SliceHeader sh[2] = { 0 };
        int at = i % 8, end = at, enabled = i % 13 != 0;
        if (i % 41 == 0)
            count = 65536;
        ue(bytes, &end, count);
        ue(bytes, &end, width ? width - 1 : UINT32_MAX);
        if (width && width <= 32 && count < 20)
            for (unsigned j = 0; j < count; j++)
                bits(bytes, &end, next(&seed), width);
        int length = i % 7 == 0 ? (end - at) / 2 + at : end + 1;
        int status[2], consumed[2];
        refuse_at = i % 5;
        for (unsigned side = 0; side < 2; side++) {
            GetBitContext gb;
            init_get_bits(&gb, bytes, length);
            skip_bits_long(&gb, at);
            attempt = 0;
            status[side] = side ? hevc_entry_header(&sh[side], s, &gb, enabled)
                                : stock_header(&sh[side], s, &gb, enabled);
            consumed[side] = get_bits_count(&gb);
        }
        if (status[0] != status[1] || consumed[0] != consumed[1] ||
            sh[0].num_entry_point_offsets != sh[1].num_entry_point_offsets ||
            !!sh[0].entry_point_offset != !!sh[1].entry_point_offset ||
            !!sh[0].size != !!sh[1].size || !!sh[0].offset != !!sh[1].offset ||
            (sh[0].num_entry_point_offsets && memcmp(sh[0].entry_point_offset, sh[1].entry_point_offset,
                  sh[0].num_entry_point_offsets * sizeof(*sh[0].entry_point_offset)))) {
            fprintf(stderr, "header %u: status %d/%d, consumed %d/%d, entries %d/%d\n", i,
                    status[0], status[1], consumed[0], consumed[1],
                    sh[0].num_entry_point_offsets, sh[1].num_entry_point_offsets);
            return 1;
        }
        for (int k = 0; k < 2; k++) {
            av_free(sh[k].entry_point_offset);
            av_free(sh[k].offset);
            av_free(sh[k].size);
        }
    }
    av_free(s);
    return 0;
}

static int offsets(void)
{
    HEVCContext *s = av_mallocz(sizeof(*s));
    for (uint32_t test = 0; test < 10000; test++) {
        unsigned widths[9], encoded[9];
        int skipped[32], as_bytes[32], offsets[10], sizes[10], got_offsets[10], got_sizes[10];
        int count = 1 + test % 9, nskip = test % 33, swapped = test % 2;
        uint32_t seed = test + 3;
        int position = 0, start = test % 7, length = start + test % 96;
        for (int j = 0; j < count; j++) {
            widths[j] = test % 19 == 0 && !j ? UINT32_MAX : next(&seed) % 16;
            encoded[j] = swapped ? av_bswap32(widths[j]) : widths[j];
        }
        for (int j = 0; j < nskip; j++) {
            position += next(&seed) % 4;
            skipped[j] = position;
            as_bytes[j] = swapped ? av_bswap32(position) : position;
        }
        memset(offsets, 0xa5, sizeof(offsets));
        memset(sizes, 0x5a, sizeof(sizes));
        memcpy(got_offsets, offsets, sizeof(offsets));
        memcpy(got_sizes, sizes, sizeof(sizes));
        s->sh.num_entry_point_offsets = count;
        s->sh.data_offset = start;
        s->sh.entry_point_offset = widths;
        s->sh.offset = offsets;
        s->sh.size = sizes;
        H2645NAL nal = { .skipped_bytes = nskip, .skipped_bytes_pos = skipped, .size = length };
        int stock = stock_offsets(s, &nal, length);
        int ok = vive_hevc_entry_offsets((uint8_t *)encoded, 4 * count, (uint8_t *)as_bytes, 4 * nskip,
                                         (uint8_t *)got_offsets, 4 * (count + 1), (uint8_t *)got_sizes,
                                         4 * (count + 1), start, length, swapped != HAVE_BIGENDIAN);
        for (int j = 0; j <= count; j++) {
            if (swapped) {
                got_offsets[j] = av_bswap32(got_offsets[j]);
                got_sizes[j] = av_bswap32(got_sizes[j]);
            }
            if (ok != (stock >= 0) || got_offsets[j] != offsets[j] || got_sizes[j] != sizes[j]) {
                fprintf(stderr, "offset table %u, entry %d: status %d/%d, offsets %d/%d, sizes %d/%d\n",
                        test, j, stock, ok, offsets[j], got_offsets[j], sizes[j], got_sizes[j]);
                return 1;
            }
        }
    }
    av_free(s);
    return 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    if (headers() || offsets())
        return 1;
    puts("2,000 entry headers and 10,000 escape-position tables matched stock");
    return 0;
}
