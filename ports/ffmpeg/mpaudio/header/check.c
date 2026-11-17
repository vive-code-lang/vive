/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mpegaudiodecheader.h"

bool vive_mpa_valid_header(uint64_t);
int stock_fields(MPADecodeHeader *, uint32_t);
int stock_values(uint32_t, int *, int *, int *, int *, enum AVCodecID *);

typedef struct {
    int rate, channels, samples, bitrate;
    enum AVCodecID codec;
} Values;

static unsigned accepted, free_format, invalid;

static void compare(uint32_t header)
{
    MPADecodeHeader stock, checked;
    memset(&stock, 0x5a, sizeof(stock));
    memcpy(&checked, &stock, sizeof(stock));
    int result = stock_fields(&stock, header);
    assert(vive_mpa_valid_header(header) == (result >= 0));
    assert(avpriv_mpegaudio_decode_header(&checked, header) == result);
    assert(!memcmp(&stock, &checked, sizeof(stock)));
    if (result == 0) ++accepted;
    else if (result == 1) ++free_format;
    else ++invalid;

    for (int adu = 0; adu < 2; ++adu) {
        Values a = {17, 19, 23, 29, adu ? AV_CODEC_ID_MP3ADU : AV_CODEC_ID_NONE};
        Values b = a;
        int size = stock_values(header, &a.rate, &a.channels, &a.samples, &a.bitrate, &a.codec);
        assert(ff_mpa_decode_header(header, &b.rate, &b.channels, &b.samples, &b.bitrate, &b.codec) == size);
        assert(a.rate == b.rate && a.channels == b.channels && a.samples == b.samples &&
               a.bitrate == b.bitrate && a.codec == b.codec);
    }
}

int main(void)
{
    /* Every combination of version, layer, CRC, bitrate, rate, padding, mode and extension. */
    for (uint32_t fields = 0; fields < (1u << 16); ++fields)
        compare(0xffe00000u | ((fields >> 4) << 9) | ((fields & 15) << 4));
    for (unsigned bit = 21; bit < 32; ++bit)
        compare(0xfffb9000u ^ (1u << bit));
    printf("%u valid, %u free-format, %u invalid header words\n", accepted, free_format, invalid);
}
