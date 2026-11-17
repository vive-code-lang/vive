/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/h2645_parse.c"

/* Record the real private reader's result, cursor, and fields left in the
 * reusable public packet structure. Include the atomic early-error writes. */
int main(void)
{
    static int (*const parse[])(H2645NAL *, void *) = {
        h264_parse_nal_header, hevc_parse_nal_header,
        vvc_parse_nal_header, lcevc_parse_nal_header
    };
    uint8_t data[2 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    av_log_set_level(AV_LOG_QUIET);
    for (int codec = 0; codec < 4; ++codec) {
        for (int bits = 8; bits <= 16; bits += 8) {
            for (unsigned header = 0; header < 65536; ++header) {
                H2645NAL nal = { .type = 45, .ref_idc = 3,
                                 .nuh_layer_id = 63, .temporal_id = -1 };
                data[0] = header >> 8;
                data[1] = header;
                init_get_bits(&nal.gb, data, bits);
                const int status = parse[codec](&nal, NULL);
                const int fields[] = { status, get_bits_count(&nal.gb), nal.type,
                                       nal.ref_idc, nal.nuh_layer_id, nal.temporal_id };
                if (fwrite(fields, sizeof(fields), 1, stdout) != 1)
                    return 1;
            }
        }
    }
    return 0;
}
