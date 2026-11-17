/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise nonzero borrowed padding and saturation in FFmpeg's real VLC reader. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/get_bits.h"
#include "libavcodec/mpegaudiodata.h"

bool vive_mp3_huff_padded(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

static int lane(GetBitContext *gb, int magnitude, int escape)
{
    if (magnitude == 15)
        magnitude += get_bitsz(gb, escape);
    return magnitude && get_bits1(gb) ? -magnitude : magnitude;
}

static uint32_t read_symbol(GetBitContext *gb, int book)
{
    if (book < 32) {
        int tree = ff_mpa_huff_data[book][0], escape = ff_mpa_huff_data[book][1];
        if (!tree)
            return 0;
        int symbol = get_vlc2(gb, ff_huff_vlc[tree], 7, 3);
        unsigned left = (uint16_t)lane(gb, symbol >> 5, escape);
        unsigned right = (uint16_t)lane(gb, symbol & 15, escape);
        return left | right << 16;
    }
    const VLC *table = &ff_huff_quad_vlc[book - 32];
    int mask = get_vlc2(gb, table->table, table->bits, 1);
    uint32_t result = 0;
    for (int i = 0; i < 4; ++i)
        if (mask & (8 >> i))
            result |= (uint32_t)(get_bits1(gb) ? 255 : 1) << (8*i);
    return result;
}

int main(void)
{
    uint8_t data[96];
    uint32_t random = 0x9e3779b9;
    unsigned cells = 0, stuck = 0;
    ff_mpegaudiodec_common_init_static();
    for (unsigned seed = 0; seed < 128; ++seed) {
        for (size_t i = 0; i < sizeof(data); ++i) {
            random = 1664525U * random + 1013904223U;
            data[i] = seed == 0 ? 0 : seed == 1 ? 255 : random >> 24;
        }
        for (unsigned bits = 0; bits <= 39; bits += 3) {
            uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : bits + 8U;
            for (unsigned start = 0; start <= bits + 8; ++start) {
                for (int book = 0; book < 34; ++book) {
                    GetBitContext gb;
                    assert(init_get_bits(&gb, data, bits) == 0);
                    skip_bits_long(&gb, start);
                    uint32_t symbol = read_symbol(&gb, book);
                    uint64_t next = 0, found = 0;
                    assert(vive_mp3_huff_padded(data, sizeof(data), start, cap, book, &next, &found));
                    if (found != symbol || next != (unsigned)get_bits_count(&gb)) {
                        fprintf(stderr, "seed=%u bits=%u start=%u book=%d wanted %08x/%d got %08x/%u\n",
                                seed, bits, start, book, symbol, get_bits_count(&gb), (unsigned)found, (unsigned)next);
                        return 1;
                    }
                    ++cells;
                    stuck += next == start;
                }
            }
        }
    }
    printf("%u padded VLC/sign/escape reads, %u stationary cursors\n", cells, stuck);
}
