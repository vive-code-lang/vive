/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "libavcodec/cbs_h265.c"

static void read_trace(void *ctx, GetBitContext *g, int n, const char *name, const int *sub, int64_t value)
{
    printf("r%d/%d %s=%"PRId64"\n", get_bits_count(g), n, name, value);
}

static void write_trace(void *ctx, PutBitContext *p, int n, const char *name, const int *sub, int64_t value)
{
    printf("w%d/%d %s=%"PRId64"\n", put_bits_count(p), n, name, value);
}

static void header(CodedBitstreamContext *c)
{
    const int limits[] = {0, 1, 6, 7, 8, 12, 13, 15, 16};
    const int layers[] = {0, 3, 62, 63}, times[] = {0, 1, 7};
    uint8_t input[2 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (unsigned kind = 0; kind < 64; kind++)
        for (unsigned l = 0; l < FF_ARRAY_ELEMS(layers); l++)
            for (unsigned t = 0; t < FF_ARRAY_ELEMS(times); t++)
                for (unsigned f = 0; f < 2; f++) {
                    AV_WB16(input, (f << 15) | (kind << 9) | (layers[l] << 3) | times[t]);
                    for (int e = 0; e < 3; e++) {
                        int expected = e == 0 ? -1 : (kind + (e - 1)) & 63;
                        for (int i = 0; i < FF_ARRAY_ELEMS(limits); i++) {
                            GetBitContext g;
                            H265RawNALUnitHeader h = { 0xa4, 0xb5, 0xc6 };
                            init_get_bits(&g, input, limits[i]);
                            int ret = cbs_h265_read_nal_unit_header(c, &g, &h, expected);
                            printf("h%d@%d %u %u %u\n", ret, get_bits_count(&g), h.nal_unit_type,
                                   h.nuh_layer_id, h.nuh_temporal_id_plus1);
                        }
                        for (int room = 0; room <= 2; room++) {
                            uint8_t buf[16] = {0};
                            PutBitContext p;
                            H265RawNALUnitHeader h = { kind + 64 * f, layers[l], times[t] };
                            init_put_bits(&p, buf, room);
                            int ret = cbs_h265_write_nal_unit_header(c, &p, &h, expected);
                            int n = put_bits_count(&p);
                            flush_put_bits(&p);
                            printf("H%d@%d %04x\n", ret, n, AV_RB16(buf));
                        }
                    }
                }
}

static void packing(CodedBitstreamContext *c)
{
    uint8_t in[16 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (unsigned seed = 0; seed < 6; seed++) {
        for (int j = 0; j < 16; j++)
            in[j] = seed == 0 ? 0 : seed == 1 ? 0xff : seed * (31 + j * 17);
        for (int start = 0; start < 8; start++)
            for (int n = 0; n < 35; n++) {
                for (int k = 0; k < 4; k++) {
                    GetBitContext g;
                    init_get_bits(&g, in, start + n);
                    skip_bits_long(&g, start);
                    H265RawExtensionData e = { .bit_length = 123 };
                    if (k == 3) av_max_alloc(1);
                    int err = k == 0 ? cbs_h265_read_rbsp_trailing_bits(c, &g) :
                              k == 1 ? cbs_h265_read_byte_alignment(c, &g) :
                                       cbs_h265_read_extension_data(c, &g, &e);
                    av_max_alloc(INT_MAX);
                    printf("p%d@%d %zu %d\n", err, get_bits_count(&g), e.bit_length, !!e.data_ref);
                    if (e.data) fwrite(e.data, 1, (e.bit_length + 7) / 8, stdout);
                    av_buffer_unref(&e.data_ref);
                }
                uint8_t buf[16] = {0};
                for (int k = 0; k < 3; k++) {
                    PutBitContext p;
                    init_put_bits(&p, buf, 1 + seed);
                    if (start) put_bits(&p, start, 0);
                    H265RawExtensionData e = { .data = in, .bit_length = n };
                    int err = k == 0 ? cbs_h265_write_rbsp_trailing_bits(c, &p) :
                              k == 1 ? cbs_h265_write_byte_alignment(c, &p) :
                                       cbs_h265_write_extension_data(c, &p, &e);
                    int bits = put_bits_count(&p);
                    flush_put_bits(&p);
                    printf("P%d@%d\n", err, bits);
                    fwrite(buf, 1, (bits + 7) / 8, stdout);
                }
            }
    }
}

static void payloads(CodedBitstreamContext *c)
{
    const int types[] = {35, 38, 39, 40};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(types); i++) {
        unsigned kind = types[i];
        for (unsigned pattern = 0; pattern < 4; ++pattern) {
            uint8_t raw[12 + AV_INPUT_BUFFER_PADDING_SIZE] = {kind << 1, 1};
            if (kind == 35) raw[2] = 0x10 | (pattern << 5);
            else if (kind == 38) {
                memset(raw + 2, 0xff, pattern);
                raw[2 + pattern] = 0x80;
            } else {
                raw[2] = 200; raw[3] = pattern;
                memset(raw + 4, 0xaa, pattern);
                raw[4 + pattern] = 0x80;
            }
            for (int limit = 0; limit <= 64; ++limit) {
                H265RawAUD aud = {0};
                H265RawFiller filler = { .filler_size = 4 };
                H265RawSEI sei = {0};
                GetBitContext g;
                init_get_bits(&g, raw, limit);
                int err = kind == 35 ? cbs_h265_read_aud(c, &g, &aud) :
                          kind == 38 ? cbs_h265_read_filler(c, &g, &filler) :
                                       cbs_h265_read_sei(c, &g, &sei, kind == 39);
                printf("unit %u %d@%d %d,%u,%d\n", kind, err, get_bits_count(&g),
                       aud.pic_type, filler.filler_size, sei.message_list.nb_messages);
                if (err >= 0) {
                    uint8_t bytes[24] = {0};
                    for (int cap = 1; cap < 12; cap++) {
                        PutBitContext p;
                        init_put_bits(&p, bytes, cap);
                        int ret = kind == 35 ? cbs_h265_write_aud(c, &p, &aud) :
                                  kind == 38 ? cbs_h265_write_filler(c, &p, &filler) :
                                               cbs_h265_write_sei(c, &p, &sei, kind == 39);
                        int bits = put_bits_count(&p);
                        flush_put_bits(&p);
                        printf("U %u %d@%d\n", kind, ret, bits);
                        fwrite(bytes, 1, (bits + 7) / 8, stdout);
                    }
                }
                ff_cbs_sei_free_message_list(&sei.message_list);
            }
        }
    }
}

int main(int argc, char **argv)
{
    CodedBitstreamContext *c = NULL;
    if (argc != 2 || ff_cbs_init(&c, AV_CODEC_ID_HEVC, NULL) < 0) return 1;
    av_log_set_level(AV_LOG_QUIET);
    c->trace_enable = 1;
    c->trace_read_callback = read_trace;
    c->trace_write_callback = write_trace;
    if (!strcmp(argv[1], "header")) header(c);
    else if (!strcmp(argv[1], "packing")) packing(c);
    else if (!strcmp(argv[1], "payloads")) payloads(c);
    else return 2;
    ff_cbs_close(&c);
    return ferror(stdout);
}
