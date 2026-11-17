/* Included after the original common decoder so the oracle can compare its
   private packed VLC storage and the public codebook pointers. */
#include "common_adapter.h"
#include <stdio.h>
#include <string.h>

int oracle_common(void);
int oracle_common(void)
{
    int errors = 0;
    VLCElem pairs[FF_ARRAY_ELEMS(huff_vlc_tables)], quads[FF_ARRAY_ELEMS(huff_quad_vlc_tables)];
    const VLCElem *books[16];
    VLC quad_books[2];
    uint16_t bands[9][23];

    ff_mpegaudiodec_common_init_static();
    memcpy(pairs, huff_vlc_tables, sizeof(pairs));
    memcpy(quads, huff_quad_vlc_tables, sizeof(quads));
    memcpy(books, ff_huff_vlc, sizeof(books));
    memcpy(quad_books, ff_huff_quad_vlc, sizeof(quad_books));
    memcpy(bands, ff_band_index_long, sizeof(bands));
    memset(huff_vlc_tables, 0, sizeof(pairs));
    memset(huff_quad_vlc_tables, 0, sizeof(quads));
    memset(ff_huff_vlc, 0, sizeof(books));
    memset(ff_huff_quad_vlc, 0, sizeof(quad_books));
    memset(ff_band_index_long, 0, sizeof(bands));
    vive_mpa_common_layout();
    errors += !!memcmp(pairs, huff_vlc_tables, sizeof(pairs));
    errors += !!memcmp(quads, huff_quad_vlc_tables, sizeof(quads));
    errors += !!memcmp(books, ff_huff_vlc, sizeof(books));
    errors += !!memcmp(quad_books, ff_huff_quad_vlc, sizeof(quad_books));
    errors += !!memcmp(bands, ff_band_index_long, sizeof(bands));
    printf("VLC %zu pair and %zu quad entries, %zu long band offsets, %d mismatched tables\n",
           FF_ARRAY_ELEMS(pairs), FF_ARRAY_ELEMS(quads), sizeof(bands) / sizeof(bands[0][0]), errors);
    return errors;
}
