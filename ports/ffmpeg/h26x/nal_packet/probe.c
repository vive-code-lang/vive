/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/h2645_parse.h"
#include "libavcodec/defs.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static uint32_t random_word(uint32_t *s)
{
    *s = *s * 1664525U + 1013904223U;
    return *s >> 8;
}

static int packet(uint8_t *data, int width, int test, uint32_t *seed)
{
    int n = 0, count = 1 + random_word(seed) % 5;
    for (int j = 0; j < count; ++j) {
        int size = 1 + random_word(seed) % 17;
        if (width) {
            for (int i = width - 1; i >= 0; --i)
                data[n++] = size >> (i * 8);
        } else {
            if (j & 1)
                data[n++] = 0;
            data[n++] = 0; data[n++] = 0; data[n++] = 1;
        }
        int start = n;
        for (int i = 0; i < size; ++i)
            data[n++] = random_word(seed);
        if ((test + j) % 3 && size > 1) {
            data[start] &= 0x7f;
            data[start + 1] |= 1;
        }
        if (test % 4 == 1 && size >= 7) {
            data[start + 2] = data[start + 3] = 0;
            data[start + 4] = j % 4;
        }
        if (test % 4 == 2 && size >= 2) {
            data[start] |= 1;
            data[start + 1] = 0xf9;
        }
    }
    if (test % 8 == 3 && n >= 4)
        AV_WB32(data + n - 4, 0x1e0);
    if (test % 8 == 4)
        n -= n / 3;
    if (test % 8 == 5)
        memset(data, 0xff, FFMIN(n, 4));
    if (test % 8 == 6)
        memset(data, 0, n);
    if (test % 8 == 7)
        n = test % 4;
    memset(data + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return n;
}

static void inspect(H2645Packet *p, uint8_t *data, int n, int width, int codec, int flags)
{
    int ret = ff_h2645_packet_split(p, data, n, NULL, width, codec, flags);
    printf("%d %d %d %u %d %d %d %d\n", ret, p->nb_nals, p->nals_allocated, p->nal_buffer_size,
           p->rbsp.rbsp_buffer_size, p->rbsp.rbsp_buffer_alloc_size, !!p->rbsp.rbsp_buffer,
           !!p->rbsp.rbsp_buffer_ref);
    for (int i = 0; i < p->nb_nals; ++i) {
        H2645NAL *nal = &p->nals[i];
        printf(" %d %d %d %d %d %d %d %d %d %td %d %d\n", nal->type, nal->ref_idc,
               nal->nuh_layer_id, nal->temporal_id, nal->size, nal->size_bits, nal->raw_size,
               get_bits_count(&nal->gb), nal->data == nal->raw_data, nal->raw_data - data,
               nal->skipped_bytes_pos_size, nal->skipped_bytes);
        for (int k = 0; k < nal->skipped_bytes; ++k)
            printf(" %d", nal->skipped_bytes_pos[k]);
        putchar('\n');
        for (int k = 0; k < nal->size; ++k)
            printf("%02x", nal->data[k]);
        putchar('\n');
    }
}

static int allocation_failures(void)
{
    /* Warm one record and enough RBSP workspace. The second NAL then needs
     * a new record and its own skipped-position array. Exercise failure at
     * either allocation and check that the packet works on the next call. */
    uint8_t data[1600 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
    const size_t ceilings[] = { 2, 2 * sizeof(H2645NAL) + 128 };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(ceilings); ++i) {
        H2645Packet pkt = {0};
        memset(data, 0x65, 1600);
        AV_WB32(data, 0x165);
        int ret = ff_h2645_packet_split(&pkt, data, 1600, NULL, 0, AV_CODEC_ID_H264,
                                        H2645_FLAG_SMALL_PADDING);
        if (ret < 0 || pkt.nb_nals != 1)
            return 1;
        AV_WB32(data + 16, 0x165);
        av_max_alloc(ceilings[i]);
        ret = ff_h2645_packet_split(&pkt, data, 1600, NULL, 0, AV_CODEC_ID_H264,
                                    H2645_FLAG_SMALL_PADDING);
        av_max_alloc(SIZE_MAX);
        printf(" refusal %d %d %d %u\n", ret, pkt.nb_nals, pkt.nals_allocated, pkt.nal_buffer_size);
        if (ret != AVERROR(ENOMEM) || pkt.nb_nals != 1)
            return 1;
        ret = ff_h2645_packet_split(&pkt, data, 1600, NULL, 0, AV_CODEC_ID_H264,
                                    H2645_FLAG_SMALL_PADDING);
        printf(" recovery %d %d %d %u\n", ret, pkt.nb_nals, pkt.nals_allocated, pkt.nal_buffer_size);
        if (ret < 0 || pkt.nb_nals != 2)
            return 1;
        ff_h2645_packet_uninit(&pkt);
    }
    return 0;
}

static int lcevc_stream(const char *path)
{
    FILE *file = fopen(path, "rb");
    if (!file)
        return 1;
    fseek(file, 0, SEEK_END);
    long size = ftell(file);
    rewind(file);
    if (size < 0 || size > INT_MAX) {
        fclose(file);
        return 1;
    }
    uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!data || fread(data, 1, size, file) != (size_t)size) {
        fclose(file);
        av_free(data);
        return 1;
    }
    fclose(file);
    H2645Packet pkt = {0};
    inspect(&pkt, data, size, 0, AV_CODEC_ID_LCEVC, H2645_FLAG_SMALL_PADDING);
    int empty = !pkt.nb_nals;
    ff_h2645_packet_uninit(&pkt);
    av_free(data);
    return empty;
}

int main(int argc, char **argv)
{
    const int codecs[] = { AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_VVC, AV_CODEC_ID_LCEVC };
    uint32_t seed = 2645;
    uint8_t data[256 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned c = 0; c < FF_ARRAY_ELEMS(codecs); ++c) {
        for (int width = 0; width <= 4; ++width) {
            for (int mode = 0; mode < 4; ++mode) {
                int flags = (!!width * H2645_FLAG_IS_NALFF) |
                            ((mode & 1) * H2645_FLAG_SMALL_PADDING) |
                            ((mode >> 1) * H2645_FLAG_USE_REF);
                H2645Packet pkt = { 0 };
                for (int i = 0; i < 64; ++i) {
                    int n = packet(data, width, i, &seed);
                    AVBufferRef *held = NULL;
                    if (i % 7 == 3 && pkt.rbsp.rbsp_buffer_ref)
                        held = av_buffer_ref(pkt.rbsp.rbsp_buffer_ref);
                    if (i == 0)
                        av_max_alloc(2);
                    inspect(&pkt, data, n, width, codecs[c], flags);
                    if (i == 0)
                        av_max_alloc(SIZE_MAX);
                    if (held) {
                        printf(" retained %d\n", av_buffer_get_ref_count(held));
                        av_buffer_unref(&held);
                    }
                }
                ff_h2645_packet_uninit(&pkt);
                printf(" closed %d %d %u %d %d\n", !!pkt.nals, pkt.nals_allocated, pkt.nal_buffer_size,
                       !!pkt.rbsp.rbsp_buffer_ref, !!pkt.rbsp.rbsp_buffer);
                ff_h2645_packet_uninit(&pkt);
            }
        }
    }
    if (allocation_failures())
        return 1;
    for (int i = 1; i < argc; ++i)
        if (lcevc_stream(argv[i]))
            return 1;
    return 0;
}
