/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/dovi_isom.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static uint32_t noise = 9320141;
static uint32_t draw(void)
{
    noise ^= noise << 13;
    noise ^= noise >> 17;
    noise ^= noise << 5;
    return noise;
}

static void record_log(void *ctx, int level, const char *fmt, va_list args)
{
    printf("log %d ", level);
    vprintf(fmt, args);
}

static void payload(const AVPacketSideData *sd, int count)
{
    for (int i = 0; i < count; i++) {
        printf("side %d %zu\n", sd[i].type, sd[i].size);
        fwrite(sd[i].data, 1, sd[i].size, stdout);
    }
}

int main(void)
{
    AVFormatContext *format = avformat_alloc_context();
    AVStream *st = avformat_new_stream(format, NULL);
    AVCodecParameters *par = st->codecpar;
    const uint64_t sizes[] = {0, 1, 2, 3, 4, 5, 6, 24, 1U << 30, (1U << 30) + 1, UINT64_MAX};
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(record_log);
    for (unsigned i = 0; i < 264; i++) {
        uint8_t src[24];
        for (unsigned k = 0; k < sizeof(src); k++) src[k] = draw();
        uint64_t size = sizes[i % FF_ARRAY_ELEMS(sizes)];
        int expect = size < 4 || size > (1U << 30) ? AVERROR_INVALIDDATA : 0;
        int ret = ff_isom_parse_dvcc_dvvc(NULL, st, src, size);
        printf("read %d %d\n", ret, par->nb_coded_side_data);
        if (ret != expect) return 1;
        payload(par->coded_side_data, par->nb_coded_side_data);
    }
    for (unsigned profile = 0; profile < 256; profile++) {
        AVDOVIDecoderConfigurationRecord v = {
            .dv_profile = profile, .dv_level = draw(), .dv_version_major = draw(), .dv_version_minor = draw(),
            .rpu_present_flag = profile & 1 ? draw() : 0, .el_present_flag = profile & 2 ? draw() : 0,
            .bl_present_flag = profile & 4 ? draw() : 0, .dv_bl_signal_compatibility_id = draw(),
            .dv_md_compression = draw() % 4,
        };
        uint8_t frame[ISOM_DVCC_DVVC_SIZE+2];
        memset(frame, 0x89, sizeof(frame));
        ff_isom_put_dvcc_dvvc(NULL, frame+1, &v);
        if (frame[0] != 0x89 || frame[sizeof(frame)-1] != 0x89) return 2;
        fwrite(frame, 1, sizeof(frame), stdout);
    }
    av_packet_side_data_free(&par->coded_side_data, &par->nb_coded_side_data);
    uint8_t dummy[5] = {1, 2, 0x12, 0xdb, 0x45};
    size_t allocation;
    AVDOVIDecoderConfigurationRecord *probe = av_dovi_alloc(&allocation);
    if (!probe) return 3;
    av_free(probe);
    AVPacketSideData *existing = av_packet_side_data_new(&par->coded_side_data, &par->nb_coded_side_data,
                                                         AV_PKT_DATA_A53_CC, 1, 0);
    if (!existing) return 4;
    existing->data[0] = 0x9b;
    /* The config itself fits this second limit but growing the array does not. */
    for (unsigned k = 0; k < 2; k++) {
        av_max_alloc(k ? allocation : 1);
        int ret = ff_isom_parse_dvcc_dvvc(NULL, st, dummy, sizeof(dummy));
        av_max_alloc(INT_MAX);
        printf("fault %d %d %d\n", k, ret, par->nb_coded_side_data);
        if (ret != AVERROR(ENOMEM) || par->nb_coded_side_data != 1) return 5;
        payload(par->coded_side_data, par->nb_coded_side_data);
    }
    if (ff_isom_parse_dvcc_dvvc(NULL, st, dummy, 4) != 0 || par->nb_coded_side_data != 2) return 6;
    av_max_alloc(allocation);
    int ret = ff_isom_parse_dvcc_dvvc(NULL, st, dummy, 5);
    av_max_alloc(INT_MAX);
    if (ret || par->nb_coded_side_data != 2) return 7;
    payload(par->coded_side_data, par->nb_coded_side_data);
    avformat_free_context(format);
    return ferror(stdout);
}
