/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "state.h"
#include "libavutil/avassert.h"
#ifdef VIVE_RV34_ENTROPY_LOCAL
#include VIVE_RV34_ENTROPY_LOCAL
#else
#include "rv34_entropy.h"
#endif

static av_cold void rv34_gen_vlc_ext(const uint8_t *lengths, int size, VLC *vlc,
                                    const uint8_t *symbols, int *offset)
{
    uint8_t counts[17 * 4], records[MAX_VLC_SIZE * 4];
    uint64_t width, finish;
    av_assert0(vive_rv34_vlc_book(lengths, size, symbols, symbols ? size : 0, counts, sizeof(counts),
                                 records, sizeof(records), (uint8_t *)table_data, sizeof(table_data),
                                 *offset, HAVE_BIGENDIAN, &width, &finish));
    *vlc = (VLC){ .bits = width, .table = table_data + *offset, .table_size = finish - *offset,
                  .table_allocated = FF_ARRAY_ELEMS(table_data) - *offset };
    *offset = finish;
}

static inline RV34VLC *choose_vlc_set(int quant, int modifier, int type)
{
    uint64_t set;
    av_assert0(vive_rv34_vlc_set(quant, modifier, !!type, &set));
    return type ? &inter_vlcs[set] : &intra_vlcs[set];
}

static int rv34_decode_cbp(GetBitContext *gb, const RV34VLC *vlc, int table)
{
    uint8_t state[24] = {0};
    uint32_t cbp[4][2];
    uint64_t pattern;
    for (int i = 0; i < 4; ++i) {
        const VLC *v = &vlc->cbp[table][i];
        cbp[i][0] = v->table - table_data;
        cbp[i][1] = v->bits;
    }
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv34_coded_pattern(gb->buffer, get_bits_bytesize(gb, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE,
               state, sizeof(state), (const uint8_t *)table_data, sizeof(table_data), (const uint8_t *)cbp, sizeof(cbp),
               vlc->cbppattern[table] - table_data, HAVE_BIGENDIAN, &pattern));
    vive_ff_store_bits(gb, state);
    return pattern;
}

static int rv34_decode_block(int16_t *dst, GetBitContext *gb, const RV34VLC *vlc,
                             int fc, int sc, int dc, int ac1, int ac2)
{
    uint8_t state[24] = {0};
    uint64_t flags;
    vive_ff_load_bits(state, gb);
    av_assert0(vive_rv34_coefficients(gb->buffer, get_bits_bytesize(gb, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE,
               state, sizeof(state), (const uint8_t *)table_data, sizeof(table_data), (uint8_t *)dst, 16 * sizeof(*dst),
               vlc->first_pattern[fc] - table_data, vlc->second_pattern[sc] - table_data,
               vlc->third_pattern[sc] - table_data, vlc->coefficient - table_data, dc, ac1, ac2, HAVE_BIGENDIAN, &flags));
    vive_ff_store_bits(gb, state);
    return flags;
}
