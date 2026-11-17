/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "libavcodec/hevc/ps.c"

static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    fprintf(stderr, "%d ", level);
    vfprintf(stderr, fmt, args);
}

int main(void)
{
    uint8_t header[16], data[1024 + AV_INPUT_BUFFER_PADDING_SIZE];
    HEVCVPS vps;
    GetBitContext gb;
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    if (!codec)
        return 2;
    av_log_set_callback(log_message);
    for (unsigned i = 0; fread(header, 1, sizeof(header), stdin) == sizeof(header); i++) {
        const unsigned bits = AV_RB16(header + 6);
        const size_t bytes = (bits + 7) / 8;
        int result, consumed;
        if (bytes > 1024 || fread(data, 1, bytes, stdin) != bytes)
            return 2;
        memset(data + bytes, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        memset(&vps, 0, sizeof(vps));
        const size_t first = offsetof(HEVCVPS, nb_layers);
        const size_t length = offsetof(HEVCVPS, data) - first;
        memset((uint8_t *)&vps + first, 0x33, length);
        vps.vps_max_layers = header[0];
        vps.vps_num_layer_sets = header[1];
        vps.vps_max_sub_layers = header[2];
        vps.num_add_layer_sets = header[3];
        vps.layer_id_in_nuh[0] = header[4];
        if (init_get_bits(&gb, data, bits) < 0)
            return 2;
        skip_bits_long(&gb, header[5]);
        fprintf(stderr, "case %u\n", i);
        if (header[0]) {
            result = decode_vps_ext(&gb, NULL, &vps, AV_RB64(header + 8));
        } else {
            HEVCParamSets ps = { 0 };
            result = ff_hevc_decode_nal_vps(&gb, codec, &ps);
            if (ps.vps_list[0])
                memcpy((uint8_t *)&vps + first, (const uint8_t *)ps.vps_list[0] + first, length);
            ff_hevc_ps_uninit(&ps);
        }
        consumed = get_bits_count(&gb);
        fwrite(&result, sizeof(result), 1, stdout);
        fwrite(&consumed, sizeof(consumed), 1, stdout);
        fwrite((uint8_t *)&vps + first, length, 1, stdout);
    }
    avcodec_free_context(&codec);
    return ferror(stdin) || ferror(stdout);
}
