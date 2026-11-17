/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Compare the registered decoder's wire decisions with the pinned FFmpeg
 * functions, including malformed number prefixes and STREAMINFO updates. */
#include "libavcodec/avcodec.h"
#include "libavcodec/flac_parse.h"
#include "libavcodec/get_bits.h"
#include "libavutil/crc.h"
#include "libavutil/intreadwrite.h"
#include "flac_vive.h"
#include <stdio.h>

static int header_case(uint8_t *src, size_t size)
{
    uint64_t got[8], want[8];
    GetBitContext gb;
    FLACFrameInfo frame = { 0 };
    init_get_bits8(&gb, src, size);
    int accept = ff_flac_decode_frame_header(NULL, &gb, &frame, 0) >= 0;
    bool ok = vive_flac_decode_header(src, size, got, got + 1, got + 2, got + 3,
                                     got + 4, got + 5, got + 6, got + 7);
    if (ok != accept)
        return 0;
    if (!accept)
        return 1;
    want[0] = get_bits_count(&gb) / 8;
    want[1] = frame.blocksize;
    want[2] = frame.ch_mode ? frame.ch_mode + 7 : frame.channels - 1;
    want[3] = frame.channels;
    want[4] = frame.samplerate;
    want[5] = frame.bps;
    want[6] = frame.frame_or_sample_num;
    want[7] = frame.is_var_size;
    return !memcmp(got, want, sizeof(got));
}

static int streaminfo_case(uint8_t *src, size_t size)
{
    AVCodecContext ctx = { .extradata = src, .extradata_size = size };
    FLACStreaminfo info = { 0 };
    uint8_t *payload;
    uint64_t got[7], want[6];
    int selected = ff_flac_is_extradata_valid(&ctx, &payload);
    int ok = vive_flac_decode_streaminfo(src, size, 0, got, got + 1, got + 2,
                                        got + 3, got + 4, got + 5, got + 6);
    if (ok != selected || !ok)
        return ok == selected;
    int ret = ff_flac_parse_streaminfo(&ctx, &info, payload);
    av_channel_layout_uninit(&ctx.ch_layout);
    want[0] = info.max_blocksize;
    want[1] = info.max_framesize;
    want[2] = info.samplerate;
    want[3] = info.channels;
    want[4] = info.bps;
    want[5] = info.samples;
    return ((ret < 0) == (got[6] != 0)) && !memcmp(want, got, sizeof(want));
}

int main(void)
{
    uint8_t src[128] = { 0 };
    unsigned headers = 0, streaminfo = 0;
    const AVCRC *crc = av_crc_get_table(AV_CRC_8_ATM);
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned codes = 0; codes < 256; ++codes) {
        for (unsigned mode = 0; mode < 256; ++mode) {
            unsigned lead = (codes + mode) & 255;
            size_t end = 5;
            src[0] = 255; src[1] = 248 | (lead & 1);
            src[2] = codes; src[3] = mode; src[4] = lead;
            for (unsigned bit = 64; (lead & 128) && (lead & bit) && bit; bit >>= 1)
                src[end++] = 0x80 | ((lead + bit) & 63);
            if (codes >> 4 == 6) src[end++] = 255;
            if (codes >> 4 == 7) { AV_WB16(src + end, 65535); end += 2; }
            if ((codes & 15) == 12) src[end++] = 7;
            if ((codes & 15) == 13 || (codes & 15) == 14) {
                AV_WB16(src + end, lead & 1 ? 57601 : 0);
                end += 2;
            }
            src[end] = av_crc(crc, 0, src, end);
            for (int corrupt = 0; corrupt < 2; ++corrupt) {
                if (!header_case(src, end + 1)) {
                    fprintf(stderr, "header codes=%u mode=%u lead=%u corrupt=%d\n",
                            codes, mode, lead, corrupt);
                    return 1;
                }
                src[end] ^= 1;
                headers++;
            }
        }
    }
    for (unsigned wrapped = 0; wrapped < 2; wrapped++) {
        const unsigned at = wrapped * 8;
        memset(src, 0, sizeof(src));
        if (wrapped) memcpy(src, "fLaC", 4);
        for (unsigned value = 0; value < 64; value++) {
            AV_WB16(src + at + 2, value * 512);
            AV_WB24(src + at + 7, value * 127);
            AV_WB64(src + at + 10, (UINT64_C(123456) << 44) |
                    ((uint64_t)(value & 7) << 41) | ((uint64_t)(value & 31) << 36) |
                    (UINT64_C(1) << 35) | value);
            for (unsigned size = 30; size <= 43; size++) {
                if (!streaminfo_case(src, size)) {
                    fprintf(stderr, "STREAMINFO wrapped=%u value=%u size=%u\n", wrapped, value, size);
                    return 1;
                }
                streaminfo++;
            }
        }
    }
    printf("%u frame headers and %u STREAMINFO inputs match pinned FFmpeg\n", headers, streaminfo);
    return 0;
}
