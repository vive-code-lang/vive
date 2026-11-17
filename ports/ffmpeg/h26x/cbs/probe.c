/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdarg.h>
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_h2645.h"
#include "libavcodec/h2645_parse.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static int traces, position, length, diagnostics;
static int64_t traced;
static char text[192];

static void message(void *opaque, int level, const char *fmt, va_list ap)
{
    ++diagnostics;
    vsnprintf(text, sizeof(text), fmt, ap);
}

static void read_trace(void *opaque, GetBitContext *gb, int n, const char *name,
                       const int *subscripts, int64_t value)
{
    ++traces;
    position = get_bits_count(gb);
    length = n;
    traced = value;
}

static void write_trace(void *opaque, PutBitContext *pb, int n, const char *name,
                        const int *subscripts, int64_t value)
{
    ++traces;
    position = put_bits_count(pb);
    length = n;
    traced = value;
}

static void reset(void)
{
    traces = position = length = diagnostics = 0;
    traced = -91;
    text[0] = 0;
}

static void observe(int result, int used, uint32_t field)
{
    int64_t row[] = { result, used, field, traces, position, length, traced, diagnostics };
    fwrite(row, sizeof(row), 1, stdout);
    fwrite(text, strlen(text) + 1, 1, stdout);
}

static void codes(CodedBitstreamContext *c)
{
    const int subscripts[] = { 1, 9 };
    uint8_t input[16 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (unsigned zero = 0; zero <= 32; ++zero) {
        unsigned ends[] = { 0, zero, zero + 1, 2 * zero, 2 * zero + 1, 64 };
        for (unsigned offset = 0; offset < 8; ++offset) {
            memset(input, 0, 16);
            for (unsigned i = offset + zero; i < 96; ++i)
                if (i == offset + zero || (i * 37 + zero) % 11 < 5)
                    input[i >> 3] |= 0x80 >> (i & 7);
            for (unsigned e = 0; e < FF_ARRAY_ELEMS(ends); ++e) {
                for (unsigned mode = 0; mode < 4; ++mode) {
                    GetBitContext gb;
                    init_get_bits(&gb, input, offset + ends[e]);
                    skip_bits_long(&gb, offset);
                    uint32_t field = 0xc0decafe;
                    reset();
                    c->trace_enable = (e + offset) & 1;
                    int ret = (mode & 1) ?
                        ff_cbs_read_se_golomb(c, &gb, "field", subscripts, (int32_t *)&field,
                                             mode & 2 ? -3 : INT32_MIN, mode & 2 ? 6 : INT32_MAX) :
                        ff_cbs_read_ue_golomb(c, &gb, "field", subscripts, &field,
                                             mode & 2 ? 2 : 0, mode & 2 ? 6 : UINT32_MAX);
                    observe(ret, get_bits_count(&gb), field);
                }
                GetBitContext gb;
                init_get_bits(&gb, input, offset + ends[e]);
                skip_bits_long(&gb, offset);
                int tails[] = { ff_cbs_h2645_read_more_rbsp_data(&gb),
                                ff_cbs_h2645_payload_extension_present(&gb, 2, (int)ends[e]) };
                fwrite(tails, sizeof(tails), 1, stdout);
            }
        }
    }
    const uint32_t values[] = { 0, 1, 2, 3, 4, 127, 255, 0x7fffffff, 0x80000001,
                                0xfffffffe, 0xffffffff };
    for (unsigned v = 0; v < FF_ARRAY_ELEMS(values); ++v) {
        for (unsigned mode = 0; mode < 4; ++mode) {
            if (values[v] == UINT32_MAX && mode == 0)
                continue;
            for (int capacity = 0; capacity <= 12; ++capacity) {
                uint8_t data[32];
                memset(data, 0xa5, sizeof(data));
                PutBitContext pb;
                init_put_bits(&pb, data, capacity);
                if (capacity)
                    put_bits(&pb, v & 7, 0);
                reset();
                c->trace_enable = capacity & 1;
                int ret = (mode & 1) ?
                    ff_cbs_write_se_golomb(c, &pb, "field", subscripts, (int32_t)values[v],
                                          mode & 2 ? -3 : INT32_MIN, mode & 2 ? 5 : INT32_MAX) :
                    ff_cbs_write_ue_golomb(c, &pb, "field", subscripts, values[v],
                                          mode & 2 ? 2 : 0, mode & 2 ? 6 : UINT32_MAX);
                observe(ret, put_bits_count(&pb), values[v]);
                flush_put_bits(&pb);
                fwrite(data, sizeof(data), 1, stdout);
            }
        }
    }
}

static void slices(CodedBitstreamContext *c)
{
    uint8_t input[32 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (int n = 1; n <= 14; ++n) {
        for (int from = 0; from < n * 8; ++from) {
            unsigned room = from / 8 == n - 1 ? 8 - from % 8 : 8;
            for (unsigned zeros = 0; zeros < room; ++zeros) {
                for (int i = 0; i < n; ++i)
                    input[i] = i * 23 + 5;
                input[n - 1] = (0xd3U << zeros) & 255;
                for (int pos = 0; pos < 8; ++pos) {
                    for (int short_output = 0; short_output < 2; ++short_output) {
                        uint8_t dst[32];
                        memset(dst, 0xa5, sizeof(dst));
                        PutBitContext pb;
                        init_put_bits(&pb, dst, short_output ? n : sizeof(dst));
                        put_bits(&pb, pos, (1U << pos) - 1);
                        int ret = ff_cbs_h2645_write_slice_data(c, &pb, input, n, from);
                        const int row[] = { ret, put_bits_count(&pb) };
                        fwrite(row, sizeof(row), 1, stdout);
                        flush_put_bits(&pb);
                        fwrite(dst, sizeof(dst), 1, stdout);
                    }
                }
            }
        }
    }
}

static void fragments(CodedBitstreamContext *c)
{
    const enum AVCodecID codecs[] = { AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_VVC, AV_CODEC_ID_LCEVC };
    uint8_t storage[4][20];
    for (unsigned family = 0; family < FF_ARRAY_ELEMS(codecs); ++family) {
        CodedBitstreamType codec = { .codec_id = codecs[family] };
        c->codec = &codec;
        for (int test = 0; test < 64; ++test) {
            CodedBitstreamUnit units[4] = {0};
            CodedBitstreamFragment frag = { .units = units, .nb_units = test ? 4 : 0, .data_bit_padding = 6 };
            for (int i = 0; i < 4; ++i) {
                for (int j = 0; j < 20; ++j)
                    storage[i][j] = (j + i) % 4 ? 0 : (3 * test + j) % 13;
                units[i].type = (test + 9 * i) % 64;
                units[i].data = storage[i];
                units[i].data_size = (test + 2 * i) % sizeof(storage[i]);
                units[i].data_bit_padding = (test + i) % 9 - 1;
            }
            reset();
            if (test == 1)
                av_max_alloc(1);
            int ret = ff_cbs_h2645_assemble_fragment(c, &frag);
            av_max_alloc(SIZE_MAX);
            observe(ret, frag.data_bit_padding, frag.data_size);
            if (frag.data_ref)
                fwrite(frag.data, frag.data_size + AV_INPUT_BUFFER_PADDING_SIZE, 1, stdout);
            av_buffer_unref(&frag.data_ref);
        }
        for (int fail = 0; fail < 2; ++fail) {
            AVBufferRef *input = av_buffer_allocz(64), *rbsp = av_buffer_allocz(64);
            CodedBitstreamFragment frag = { .data_ref = av_buffer_ref(input) };
            H2645NAL nals[4] = { 0 };
            H2645Packet packet = { .nals = nals, .nb_nals = 4, .rbsp.rbsp_buffer_ref = rbsp };
            for (int i = 0; i < 4; ++i) {
                nals[i].raw_data = input->data + 8 * i;
                nals[i].data = i & 1 ? rbsp->data + 8 * i : nals[i].raw_data;
                nals[i].size = 8;
                nals[i].nuh_layer_id = i == 1 ? -1 : i ? 1 : 0;
                nals[i].type = i < 2 ? 1 : 33;
                if (i != 3)
                    ((uint8_t *)nals[i].data)[i] = 0x80;
            }
            reset();
            if (fail)
                av_max_alloc(1);
            int ret = ff_cbs_h2645_fragment_add_nals(c, &frag, &packet);
            av_max_alloc(SIZE_MAX);
            observe(ret, frag.nb_units, av_buffer_get_ref_count(input));
            for (int i = 0; i < frag.nb_units; ++i) {
                const int row[] = { frag.units[i].type, frag.units[i].data_size,
                                    frag.units[i].data_ref->buffer == rbsp->buffer };
                fwrite(row, sizeof(row), 1, stdout);
            }
            ff_cbs_fragment_free(&frag);
            av_buffer_unref(&input);
            av_buffer_unref(&rbsp);
        }
    }
}

int main(int argc, char **argv)
{
    if (argc != 2)
        return 1;
    CodedBitstreamContext c = { .trace_read_callback = read_trace, .trace_write_callback = write_trace };
    av_log_set_callback(message);
    if (!strcmp(argv[1], "codes")) codes(&c);
    else if (!strcmp(argv[1], "slices")) slices(&c);
    else if (!strcmp(argv[1], "fragments")) fragments(&c);
    else return 1;
    return ferror(stdout);
}
