/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <stdint.h>
#include <stdio.h>
#define ff_dash_muxer dash_segment_test_muxer
#include "libavformat/dashenc.c"

int main(void)
{
    AVFormatContext *fmt = avformat_alloc_context();
    AVFormatContext *sub = avformat_alloc_context();
    DASHContext ctx = { 0 };
    OutputStream os = { .ctx = sub, .init_seg_name = "init$Number$",
                        .media_seg_name = "media$Time$", .initfile = "input.m4s",
                        .init_start_pos = 9, .init_range_length = 120, .last_duration = 5,
                        .seg_duration = 8, .nb_segments = 6, .segment_index = 11 };
    Segment rows[6];
    Segment *segments[6];
    if (!fmt || !sub || !avformat_new_stream(sub, NULL))
        return 1;
    fmt->priv_data = &ctx;
    sub->streams[0]->time_base = (AVRational){1, 48000};
    os.segments = segments;
    for (int i = 0; i < 6; i++) {
        rows[i] = (Segment){ .time = i == 4 ? 11 : i * 4, .duration = i == 5 ? 14 : 4,
                             .start_pos = 30000 + i * 1200, .range_length = 1200,
                             .index_length = i % 2 ? 100 : 0 };
        snprintf(rows[i].file, sizeof(rows[i].file), "item-%d", i);
        segments[i] = &rows[i];
    }
    for (int mask = 0; mask < 128; mask++) {
        AVIOContext *io;
        uint8_t *buf;
        int size;
        if (avio_open_dyn_buf(&io) < 0)
            return 1;
        ctx.use_template = !!(mask & 1);
        ctx.use_timeline = !!(mask & 2);
        ctx.single_file = !!(mask & 4);
        ctx.window_size = mask & 8 ? 3 : 0;
        ctx.streaming = !!(mask & 16);
        ctx.presentation_time_offset = mask & 32 ? 1789 : 0;
        ctx.lhls = !!(mask & 32);
        os.availability_time_offset = mask & 16 ? 1.275 : -0.0;
        output_segment_list(&os, io, fmt, 0, !!(mask & 64));
        write_time(io, (mask - 64LL) * 370137147LL);
        size = avio_close_dyn_buf(io, &buf);
        if (size < 0 || fwrite(buf, 1, size, stdout) != (size_t)size)
            return 1;
        av_free(buf);
    }
    fmt->priv_data = NULL;
    avformat_free_context(fmt);
    avformat_free_context(sub);
    return 0;
}
