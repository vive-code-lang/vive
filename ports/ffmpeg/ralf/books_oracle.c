/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include "libavutil/intreadwrite.h"
/* Call the pinned decoder's private book constructor for the independent
   expectation. Keep its codec registration out of the public registry. */
#define ff_ralf_decoder ralf_oracle_registration
#include "libavcodec/ralf.c"
#undef ff_ralf_decoder

bool vive_ralf_build(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint8_t *, size_t, uint64_t *);

static const struct Family {
    const char *name;
    const uint8_t *data;
    size_t stride;
    int rows, symbols;
} families[] = {
    {"filter", filter_param_def[0], sizeof(filter_param_def[0]), 1, FILTERPARAM_ELEMENTS},
    {"bias", bias_def[0], sizeof(bias_def[0]), 1, BIAS_ELEMENTS},
    {"mode", coding_mode_def[0], sizeof(coding_mode_def[0]), 1, CODING_MODE_ELEMENTS},
    {"coeff", filter_coeffs_def[0][0][0], sizeof(filter_coeffs_def[0][0][0]), 110, FILTER_COEFFS_ELEMENTS},
    {"short", short_codes_def[0][0], sizeof(short_codes_def[0][0]), 15, SHORT_CODES_ELEMENTS},
    {"long", long_codes_def[0][0], sizeof(long_codes_def[0][0]), 125, LONG_CODES_ELEMENTS},
};

int main(void)
{
    static uint8_t cells[554956 * 4], directory[759 * 8];
    uint8_t ranks[34], records[644 * 4];
    uint64_t count;
    memset(directory, 0xa5, sizeof(directory));
    memset(records, 0xd3, sizeof(records));
    memset(ranks, 0xbd, sizeof(ranks));
    if (!vive_ralf_build(directory,sizeof(directory),cells,sizeof(cells),ranks,sizeof(ranks),
                         records,sizeof(records),&count)) {
        fprintf(stderr, "checked VLC construction failed\n");
        return 1;
    }
    unsigned int id = 0, offset = 0;
    for (int bank = 0; bank < 3; ++bank)
        for (size_t f = 0; f < sizeof(families)/sizeof(*families); ++f) {
            const struct Family *family = &families[f];
            for (int row = 0; row < family->rows; ++row, ++id) {
                VLC reference = {0};
                const uint8_t *lengths = family->data + (bank*family->rows + row)*family->stride;
                if (init_ralf_vlc(&reference, lengths, family->symbols) < 0)
                    return 2;
                if (AV_RL32(directory + 8*id) != offset || directory[8*id+4] != reference.bits ||
                    offset + reference.table_size > count) {
                    fprintf(stderr, "book %d/%s/%d has incorrect base or width\n",bank,family->name,row);
                    return 1;
                }
                for (int i = 0; i < reference.table_size; ++i) {
                    const uint8_t *v = cells + 4*(offset+i);
                    VLCElem expected = reference.table[i];
                    if (AV_RL16(v) != (uint16_t)expected.sym || AV_RL16(v+2) != (uint16_t)expected.len) {
                        fprintf(stderr, "book %d/%s/%d cell %d: stock (%d,%d), checked (%d,%d)\n",
                                bank,family->name,row,i,expected.sym,expected.len,(int16_t)AV_RL16(v),(int16_t)AV_RL16(v+2));
                        return 1;
                    }
                }
                offset += reference.table_size;
                ff_vlc_free(&reference);
            }
        }
    if (count != offset || count*4 != sizeof(cells) || id*8 != sizeof(directory))
        return 1;
    printf("%u RALF books and %" PRIu64 " VLC entries match pinned FFmpeg\n",id,count);
    return 0;
}
