/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_initialize.h>

bool ff_aac_boot_spectral(uint64_t ref, uint64_t i, uint64_t depth)
{
    VLCInitState *state = (VLCInitState *)(uintptr_t)ref;
#define VIVE_AAC_TABLE_ENTRY(tab) tab[i], sizeof(tab[i][0]), sizeof(tab[i][0])
    ff_vlc_spectral[i] = ff_vlc_init_tables_sparse(state, depth, ff_aac_spectral_sizes[i],
        VIVE_AAC_TABLE_ENTRY(ff_aac_spectral_bits), VIVE_AAC_TABLE_ENTRY(ff_aac_spectral_codes),
        VIVE_AAC_TABLE_ENTRY(ff_aac_codebook_vector_idx), 0);
#undef VIVE_AAC_TABLE_ENTRY
#if CONFIG_LIBVIVE_AAC_CLASSIC
    ff_vive_aac_publish_spectral_extent(i, state->table);
#endif
    return true;
}

bool ff_aac_boot_scale(uint64_t depth)
{
    VLC_INIT_STATIC_TABLE(ff_vlc_scalefactors, depth, FF_ARRAY_ELEMS(ff_aac_scalefactor_code),
        ff_aac_scalefactor_bits, sizeof(ff_aac_scalefactor_bits[0]), sizeof(ff_aac_scalefactor_bits[0]),
        ff_aac_scalefactor_code, sizeof(ff_aac_scalefactor_code[0]), sizeof(ff_aac_scalefactor_code[0]), 0);
    return true;
}
