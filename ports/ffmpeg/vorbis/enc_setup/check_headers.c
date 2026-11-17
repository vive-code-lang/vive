/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/vorbis_enc_data.h"

bool vive_ves_headers(uint8_t *, size_t, const uint8_t *, size_t,
                      const uint8_t *, size_t, uint64_t, uint64_t *);

int main(void)
{
    const int rates[] = { 16000, 44100, 48000, 96000 };
    const AVCodec *codec = avcodec_find_encoder_by_name("vorbis");
    if (!codec)
        return 1;
    for (size_t i = 0; i < sizeof(rates)/sizeof(*rates); i++) {
        AVCodecContext *av = avcodec_alloc_context3(codec);
        uint8_t data[50064];
        uint64_t n;
        av->sample_fmt = AV_SAMPLE_FMT_FLTP;
        av->sample_rate = rates[i];
        av->strict_std_compliance = FF_COMPLIANCE_EXPERIMENTAL;
        av_channel_layout_default(&av->ch_layout, 2);
        if (avcodec_open2(av, codec, NULL) < 0)
            return 2;
        memset(data, 0xa5, sizeof(data));
        if (!vive_ves_headers(data, sizeof(data), codebooks, sizeof(codebooks),
                              quant_tables, sizeof(quant_tables), rates[i], &n))
            return 3;
        if (n != av->extradata_size || memcmp(data, av->extradata, n)) {
            fprintf(stderr, "header length %llu reference %d\n", (unsigned long long)n, av->extradata_size);
            for (size_t at = 0; at < n && at < av->extradata_size; at++)
                if (data[at] != av->extradata[at]) {
                    fprintf(stderr, "first difference at %zu: %02x vs %02x\n", at, data[at], av->extradata[at]);
                    break;
                }
            return 4;
        }
        printf("%d Hz, %llu matching extradata bytes\n", rates[i], (unsigned long long)n);
        avcodec_free_context(&av);
    }
    return 0;
}
