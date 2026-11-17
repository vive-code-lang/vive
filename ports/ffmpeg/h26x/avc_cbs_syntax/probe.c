/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/cbs_h264.c"

static void word(uint32_t v)
{
    uint8_t b[4];
    AV_WB32(b, v);
    fwrite(b, 1, sizeof(b), stdout);
}

static void header_cases(CodedBitstreamContext *ctx)
{
    for (unsigned first = 0; first < 256; first++)
        for (int limit = 0; limit <= 10; limit++)
            for (unsigned flags = 0; flags < 4; flags++) {
                uint8_t bytes[AV_INPUT_BUFFER_PADDING_SIZE + 2] = {first, flags & 1 ? 0xff : 0};
                const uint32_t mask = flags & 2 ? UINT32_MAX : (1u << 9);
                GetBitContext gb;
                H264RawNALUnitHeader h = {2, 22, (flags >> 1) & 1, flags & 1};
                init_get_bits(&gb, bytes, limit);
                int rc = cbs_h264_read_nal_unit_header(ctx, &gb, &h, mask);
                word(rc);
                word(get_bits_count(&gb));
                fwrite(&h, 1, sizeof(h), stdout);
            }
    for (unsigned type = 0; type < 36; type++)
        for (int capacity = 0; capacity < 3; capacity++)
            for (int start = 0; start < 8; start++)
                for (unsigned flags = 0; flags < 8; flags++) {
                    uint8_t bytes[AV_INPUT_BUFFER_PADDING_SIZE + 3];
                    memset(bytes, 0x5a, sizeof(bytes));
                    H264RawNALUnitHeader h = {flags & 3, type, (flags >> 1) & 1, flags & 1};
                    PutBitContext pb;
                    init_put_bits(&pb, bytes, capacity);
                    if (start && capacity)
                        put_bits(&pb, start, 0);
                    int rc = cbs_h264_write_nal_unit_header(ctx, &pb, &h,
                                                           flags & 4 ? UINT32_MAX : 1u << 9);
                    word(rc);
                    word(put_bits_count(&pb));
                    flush_put_bits(&pb);
                    fwrite(bytes, 1, 4, stdout);
                }
}

static void trailing_cases(CodedBitstreamContext *ctx)
{
    for (unsigned first = 0; first < 256; first++)
        for (int start = 0; start < 8; start++)
            for (int end = start; end <= 8; end++) {
                uint8_t bytes[AV_INPUT_BUFFER_PADDING_SIZE + 1] = {first};
                GetBitContext gb;
                init_get_bits(&gb, bytes, end);
                skip_bits_long(&gb, start);
                word(cbs_h264_read_rbsp_trailing_bits(ctx, &gb));
                word(get_bits_count(&gb));
            }
    for (int capacity = 0; capacity < 3; capacity++)
        for (int start = 0; start < 8; start++) {
            uint8_t bytes[AV_INPUT_BUFFER_PADDING_SIZE + 3] = {0};
            PutBitContext pb;
            init_put_bits(&pb, bytes, capacity);
            if (start && capacity)
                put_bits(&pb, start, 0);
            word(cbs_h264_write_rbsp_trailing_bits(ctx, &pb));
            word(put_bits_count(&pb));
            flush_put_bits(&pb);
            fwrite(bytes, 1, 4, stdout);
        }
}

int main(void)
{
    CodedBitstreamContext *ctx = NULL;
    av_log_set_level(AV_LOG_QUIET);
    if (ff_cbs_init(&ctx, AV_CODEC_ID_H264, NULL) < 0)
        return 1;
    header_cases(ctx);
    trailing_cases(ctx);
    ff_cbs_close(&ctx);
    return ferror(stdout);
}
