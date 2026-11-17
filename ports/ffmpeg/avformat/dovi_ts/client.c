/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/mpegts.h"
#include "libavutil/dovi_meta.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static char description[512];
static void capture(void *ctx, int level, const char *format, va_list args)
{
    if (!strncmp(format, "DOVI, version:", 14))
        vsnprintf(description, sizeof(description), format, args);
}

static int descriptor(int length, unsigned seed, int limit, int existing)
{
    const size_t record_size = sizeof(AVDOVIDecoderConfigurationRecord);
    AVFormatContext *format = avformat_alloc_context();
    AVStream *stream = avformat_new_stream(format, NULL);
    AVCodecParameters *par = stream->codecpar;
    if (existing) {
        AVPacketSideData *sd = av_packet_side_data_new(&par->coded_side_data, &par->nb_coded_side_data,
                                                       AV_PKT_DATA_DOVI_CONF, record_size, 0);
        memset(sd->data, 0x95, sd->size);
    }
    uint8_t wire[16] = {DOVI_VIDEO_STREAM_DESCRIPTOR, length};
    for (int i = 0; i < length; i++)
        wire[2 + i] = (seed << (i % 3)) + 19 * i;
    wire[5] = (wire[5] & ~1) | (seed & 1);
    const uint8_t *cursor = wire;
    description[0] = 0;
    av_max_alloc(limit == 0 ? SIZE_MAX : limit == 1 ? 1 : record_size);
    int rc = ff_parse_mpeg2_descriptor(format, stream, 0x24, 1, &cursor, wire + 2 + length, NULL, 0, 0, NULL);
    av_max_alloc(SIZE_MAX);
    int state[] = {rc, (int)(cursor - wire), par->nb_coded_side_data};
    fwrite(state, sizeof(state), 1, stdout);
    if (par->nb_coded_side_data)
        fwrite(par->coded_side_data[0].data, 1, par->coded_side_data[0].size, stdout);
    fwrite(description, 1, strlen(description) + 1, stdout);
    avformat_free_context(format);
    return 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(capture);
    for (int length = 0; length <= 12; length++)
        for (unsigned seed = 0; seed < 16; seed++)
            for (int limit = 0; limit < 3; limit++)
                for (int existing = 0; existing < 2; existing++)
                    descriptor(length, seed, limit, existing);
    return ferror(stdout);
}
