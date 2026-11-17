/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/adts_header.h"
#include "libavcodec/get_bits.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static void write_result(int ret, int used, const AACADTSHeaderInfo *hdr)
{
    uint8_t bytes[44];
    const uint32_t words[] = { ret, used, hdr->object_type, hdr->chan_config, hdr->crc_absent,
                               hdr->num_aac_frames, hdr->sampling_index, hdr->sample_rate,
                               hdr->samples, hdr->bit_rate, hdr->frame_length };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(words); i++)
        AV_WL32(bytes + 4 * i, words[i]);
    fwrite(bytes, 1, sizeof(bytes), stdout);
}

static void put(uint8_t *buffer, int pos, int width, unsigned value)
{
    for (int j = 0; j < width; j++) {
        int at = pos + j, bit = 7 - (at % 8);
        buffer[at / 8] = (buffer[at / 8] & ~(1u << bit)) | ((value >> (width - j - 1) & 1) << bit);
    }
}

int main(void)
{
    unsigned state = 4131;
    for (unsigned i = 0; i < 4096; i++) {
        uint8_t buf[16 + AV_INPUT_BUFFER_PADDING_SIZE];
        int start = i % 8, size = i % 5 ? 64 : i / 5 % 65;
        AACADTSHeaderInfo hdr;
        for (unsigned b = 0; b < sizeof(buf); b++) {
            state = state * 1664525u + 1013904223u;
            buf[b] = state >> 24;
        }
        if (i % 4) put(buf, start, 12, 0xfff);
        if (i % 3) put(buf, start + 18, 4, i % 16);
        if (i % 7 == 0) put(buf, start + 30, 13, i % 9);
        GetBitContext gb;
        if (init_get_bits(&gb, buf, size) < 0) return 2;
        skip_bits_long(&gb, start);
        memset(&hdr, 0xa5, sizeof(hdr));
        int ret = ff_adts_header_parse(&gb, &hdr);
        write_result(ret, get_bits_count(&gb), &hdr);
        memset(&hdr, 0xa5, sizeof(hdr));
        ret = ff_adts_header_parse_buf(buf, &hdr);
        write_result(ret, 0, &hdr);
        uint32_t samples = 0x123456;
        uint8_t frames = 0x7f;
        ret = av_adts_header_parse(buf, &samples, &frames);
        memset(&hdr, 0, sizeof(hdr));
        hdr.samples = samples; hdr.num_aac_frames = frames;
        write_result(ret, 0, &hdr);
    }
    return ferror(stdout);
}
