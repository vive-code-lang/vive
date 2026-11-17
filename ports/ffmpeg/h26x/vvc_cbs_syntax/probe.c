/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h266.c"

static void number(uint32_t value) { fwrite(&value, sizeof(value), 1, stdout); }

static void trace(void *ctx, GetBitContext *gb, int width, const char *name, const int *subs, int64_t v)
{
    number(get_bits_count(gb)); number(width); number((uint32_t)v);
    fwrite(name, 1, strlen(name) + 1, stdout);
    number(subs ? subs[0] : 0);
    if (subs) for (int i = 1; i <= subs[0]; i++) number(subs[i]);
}
static void write_trace(void *ctx, PutBitContext *pb, int width, const char *name, const int *subs, int64_t v)
{
    number(put_bits_count(pb)); number(width); number((uint32_t)v);
    fwrite(name, 1, strlen(name) + 1, stdout);
    number(subs ? subs[0] : 0);
    if (subs) for (int i = 1; i <= subs[0]; i++) number(subs[i]);
}

static void header(CodedBitstreamContext *ctx)
{
    uint8_t data[2 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (unsigned n = 0; n < 65536; n++) {
        data[0] = n >> 8; data[1] = n;
        int lengths[] = {16, n % 17};
        for (unsigned k = 0; k < 2; k++) {
            GetBitContext gb;
            H266RawNALUnitHeader h;
            memset(&h, 0xde, sizeof(h));
            init_get_bits(&gb, data, lengths[k]);
            int expected = k ? (int)(n >> 3 & 31) : (n & 1 ? -1 : (int)(n >> 8 & 31));
            number(cbs_h266_read_nal_unit_header(ctx, &gb, &h, expected));
            number(get_bits_count(&gb));
            fwrite(&h, 1, sizeof(h), stdout);
        }
    }
    for (int n = 0; n < 64; n++)
        for (int start = 0; start < 8; start++) {
            PutBitContext pb;
            H266RawNALUnitHeader h = {.nuh_reserved_zero_bit = n & 1, .nuh_layer_id = n,
                .nal_unit_type = n & 31, .nuh_temporal_id_plus1 = n >> 2 & 7};
            uint8_t out[16] = {0};
            init_put_bits(&pb, out, 2 + (n & 1)); put_bits(&pb, start, 0);
            number(cbs_h266_write_nal_unit_header(ctx, &pb, &h, n & 2 ? -1 : n >> 1));
            number(put_bits_count(&pb));
            flush_put_bits(&pb);
            fwrite(out, 1, 4, stdout);
        }
}

static void profiles(CodedBitstreamContext *ctx)
{
    const unsigned counts[] = {0, 1, 5, 6, 7, 19, 255};
    ctx->trace_enable = 1;
    ctx->trace_read_callback = trace; ctx->trace_write_callback = write_trace;
    for (unsigned c = 0; c < FF_ARRAY_ELEMS(counts); c++)
        for (int seed = 0; seed < 8; seed++) {
            H266RawProfileTierLevel tier;
            memset(&tier, seed & 1, sizeof(tier));
            tier.general_constraints_info.gci_present_flag = (seed >> 1) & 1;
            tier.general_constraints_info.gci_num_additional_bits = counts[c];
            tier.ptl_num_sub_profiles = 3;
            tier.general_sub_profile_idc[1] = UINT32_C(0xc1ab0023);
            uint8_t out[2048 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
            PutBitContext p;
            init_put_bits(&p, out, 2048); put_bits(&p, seed, 0);
            int present = !(seed & 4), max_layer = seed % 7;
            int status = cbs_h266_write_profile_tier_level(ctx, &p, &tier, present, max_layer);
            int end = put_bits_count(&p);
            number(status); number(end); flush_put_bits(&p);
            fwrite(out, 1, (end + 7)/8, stdout);
            for (int trim = 0; trim <= 2 && end >= seed + trim; trim++) {
                H266RawProfileTierLevel read;
                memset(&read, 0x5a, sizeof(read));
                GetBitContext gb; init_get_bits(&gb, out, end - trim); skip_bits_long(&gb, seed);
                number(cbs_h266_read_profile_tier_level(ctx, &gb, &read, present, max_layer));
                number(get_bits_count(&gb)); fwrite(&read, 1, sizeof(read), stdout);
            }
        }
    ctx->trace_enable = 0;
}

static void extensions(CodedBitstreamContext *ctx)
{
    uint8_t data[24 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (int seed = 0; seed < 4; seed++)
        for (int len = 0; len <= 127; len++) {
            for (int i = 0; i < 24; i++)
                data[i] = seed == 0 ? 0 : seed == 1 ? 0xff : i * 31 + seed * 47;
            for (int fail = 0; fail <= 1; fail++) {
                H266RawExtensionData ext = {.bit_length = 99};
                GetBitContext gb; init_get_bits(&gb, data, len);
                if (fail) av_max_alloc(1);
                int r = cbs_h266_read_extension_data(ctx, &gb, &ext);
                if (fail) av_max_alloc(INT_MAX);
                number(r); number(get_bits_count(&gb)); number(ext.bit_length); number(!!ext.data_ref);
                if (ext.data) fwrite(ext.data, 1, (ext.bit_length + 7)/8, stdout);
                if (!r) {
                    PutBitContext pb;
                    uint8_t bits[160] = {0};
                    init_put_bits(&pb, bits, sizeof(bits)); put_bits(&pb, seed, 0);
                    number(cbs_h266_write_extension_data(ctx, &pb, &ext));
                    int count = put_bits_count(&pb);
                    number(count); flush_put_bits(&pb); fwrite(bits, 1, (count+7)/8, stdout);
                }
                av_buffer_unref(&ext.data_ref);
            }
        }
}

int main(int argc, char **argv)
{
    CodedBitstreamContext *ctx = NULL;
    av_log_set_level(AV_LOG_QUIET);
    if (ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) < 0) return 1;
    if (!strcmp(argv[1], "header")) header(ctx);
    if (!strcmp(argv[1], "profiles")) profiles(ctx);
    if (!strcmp(argv[1], "extension")) extensions(ctx);
    ff_cbs_close(&ctx);
    return 0;
}
