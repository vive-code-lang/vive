/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include VIVE_TEST_HEVC_PS

/* Exercise the real private helpers in each configured translation unit. */
int main(void)
{
    uint32_t header[6];
    while (fread(header, sizeof(header), 1, stdin) == 1) {
        const uint32_t op = header[0], bits = header[5];
        const size_t bytes = (bits + 7) / 8;
        uint8_t *payload = av_mallocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
        HEVCSPS sps = { 0 };
        ScalingList lists;
        GetBitContext gb;
        int result[10] = { 0 };
        if (!payload || fread(payload, 1, bytes, stdin) != bytes)
            return 2;
        sps.bit_depth = header[1];
        sps.chroma_format_idc = header[2];
        sps.pix_fmt = (int32_t)header[3];
        memset(sps.hshift, 0x31, sizeof(sps.hshift));
        memset(sps.vshift, 0x42, sizeof(sps.vshift));
        sps.pixel_shift = 0x53;
        memset(&lists, 0xa5, sizeof(lists));
        if (op == 3) {
            result[0] = map_pixel_format(NULL, &sps);
            result[1] = sps.pix_fmt;
            for (int i = 0; i < 3; ++i) {
                result[2 + i] = sps.hshift[i];
                result[5 + i] = sps.vshift[i];
            }
            result[8] = sps.pixel_shift;
        } else {
            set_default_scaling_list_data(&lists);
            if (op == 2) {
                if (init_get_bits(&gb, payload, bits) < 0)
                    return 3;
                skip_bits_long(&gb, header[4]);
                result[0] = scaling_list_data(&gb, NULL, &lists, &sps);
                result[1] = get_bits_count(&gb);
            }
        }
        fwrite(result, sizeof(result), 1, stdout);
        if (op != 3)
            fwrite(&lists, sizeof(lists), 1, stdout);
        av_free(payload);
    }
    return ferror(stdin) || ferror(stdout);
}
