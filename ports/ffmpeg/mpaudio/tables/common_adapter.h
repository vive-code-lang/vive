/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tables_api.h"

/* The FFmpeg VLC library owns the native table layout and its allocator
   cursor. The Surface initializer supplies MPEG code lengths and symbols. */
bool ff_vive_mpa_vlc_pair(uint64_t context, uint64_t book, uint64_t offset, uint64_t count,
                          const uint8_t *pairs, size_t bytes)
{
    VLCInitState *state = (VLCInitState *)(uintptr_t)context;
    ff_huff_vlc[book] = ff_vlc_init_tables_from_lengths(state, 7, count,
        mpa_hufflens + offset, 1, pairs, 2, 2, 0, 0);
    return true;
}

bool ff_vive_mpa_vlc_quad(uint64_t book, uint64_t offset, uint64_t width)
{
    VLC *vlc = &ff_huff_quad_vlc[book];
    vlc->table = huff_quad_vlc_tables + offset;
    vlc->table_allocated = 1 << width;
    return vlc_init(vlc, width, 16, mpa_quad_bits[book], 1, 1,
                    mpa_quad_codes[book], 1, 1, VLC_INIT_USE_STATIC) >= 0;
}

static void vive_mpa_common_layout(void)
{
    VLCInitState state = VLC_INIT_STATE(huff_vlc_tables);
    uint16_t pairs[256];
    av_assert0(vive_mpa_table_common(mpa_huff_sizes_minus_one, sizeof(mpa_huff_sizes_minus_one),
        mpa_huffsymbols, sizeof(mpa_huffsymbols), (const uint8_t *)ff_band_size_long,
        sizeof(ff_band_size_long), (uint8_t *)pairs, sizeof(pairs),
        (uint8_t *)ff_band_index_long, sizeof(ff_band_index_long), (uintptr_t)&state, HAVE_BIGENDIAN));
    av_assert1(state.size == 0);
}
