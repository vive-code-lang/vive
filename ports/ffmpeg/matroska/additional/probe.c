/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include MKA_IMPLEMENTATION

static void record(AVPacket *pkt)
{
    for (int i = 0; i < pkt->side_data_elems; ++i) {
        const AVPacketSideData *sd = &pkt->side_data[i];
        char type;
        uint32_t size = sd->size;
        switch (sd->type) {
        case AV_PKT_DATA_MATROSKA_BLOCKADDITIONAL: type = 'O'; break;
        case AV_PKT_DATA_LCEVC: type = 'L'; break;
        case AV_PKT_DATA_DYNAMIC_HDR10_PLUS: type = 'H'; break;
        default: continue;
        }
        putchar(type);
        fwrite(&size, sizeof(size), 1, stdout);
        fwrite(sd->data, 1, size, stdout);
    }
}

static int packets(const char *path)
{
    AVFormatContext *f = NULL;
    AVPacket *pkt = av_packet_alloc();
    int ret = avformat_open_input(&f, path, NULL, NULL);
    if (ret < 0 || !pkt)
        return 1;
    while ((ret = av_read_frame(f, pkt)) >= 0) {
        record(pkt);
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    avformat_close_input(&f);
    return ret != AVERROR_EOF;
}

static void direct(int enhancement)
{
    static const uint64_t ids[] = { 1, 2, 3, 4, 7, UINT64_C(0x10000000001) };
    MatroskaBlockAdditionMapping mappings[] = {
        { .value = 3, .type = 4 }, { .value = 4, .type = 0 }, { .value = 3, .type = 7 },
    };
    uint8_t hdr[54] = { 0xb5, 0, 0x3c, 0, 1, 4, 1, 0x40 };
    uint8_t lcevc[] = { 0xb4, 0, 0x50, 0, 0, 0, 1, 0x7b, 0xff, 0x80 };
    uint8_t other[] = { 0xb4, 0x23, 0x50, 0, 0, 0, 1, 0x7b, 0xff, 0x80 };
    struct Item { uint8_t *p; int n; } samples[] = {
        { hdr, sizeof(hdr) }, { hdr, 6 }, { hdr, 5 }, { other, sizeof(other) },
        { lcevc, 5 }, { lcevc, 0 }, { lcevc, sizeof(lcevc) },
    };
    AVFormatContext *avf = avformat_alloc_context();
    if (!avf) abort();
    for (int setting = 0; setting < 16; ++setting) {
        MatroskaDemuxContext m = { .ctx = avf, .is_webm = !!(setting & 1) };
        MatroskaTrack t = { .num = 27, .max_block_additional_id = (setting & 2) ? 3 : 0 };
        avf->strict_std_compliance = setting & 4 ? FF_COMPLIANCE_STRICT : FF_COMPLIANCE_NORMAL;
        if (setting & 8) {
            t.block_addition_mappings.nb_elem = FF_ARRAY_ELEMS(mappings);
            t.block_addition_mappings.elem = mappings;
        }
        for (int i = 0; i < FF_ARRAY_ELEMS(ids); ++i) {
            for (int item = 0; item < FF_ARRAY_ELEMS(samples); ++item) {
                if ((item + 1 == FF_ARRAY_ELEMS(samples)) != enhancement)
                    continue;
                for (int refused = 0; refused < 2; ++refused) {
                    AVPacket pkt = { 0 };
                    if (refused) av_max_alloc(1);
                    int ret = matroska_parse_block_additional(&m, &t, &pkt, samples[item].p, samples[item].n, ids[i]);
                    av_max_alloc(INT_MAX);
                    fwrite(&ret, sizeof(ret), 1, stdout);
                    record(&pkt);
                    av_packet_unref(&pkt);
                }
            }
        }
    }
    avformat_free_context(avf);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc != 2) return 1;
    if (!strcmp(argv[1], "ordinary")) { direct(0); return 0; }
    if (!strcmp(argv[1], "enhancement")) { direct(1); return 0; }
    return packets(argv[1]);
}
