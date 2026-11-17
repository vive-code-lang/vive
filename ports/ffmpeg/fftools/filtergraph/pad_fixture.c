/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile in the registered translation unit to construct real private pads. */
#include FILTER_SOURCE
#include "libavutil/display.h"

enum PadCase {
    AUDIO_LISTS, AUDIO_SELECTED, AUDIO_UNSPECIFIED, AUDIO_EMPTY_LIST,
    OUTPUT_ROTATE, INPUT_SCALE, OUTPUT_FLIP, SUBTITLE_RECT
};

static int rectangle(void)
{
    uint32_t dest[4][7], expected[4][7], palette[256] = {
        [1] = 0x33221100, [4] = 0x8844cc99, [250] = 0xffddee88
    };
    uint8_t pixels[2][5] = {{4, 1, 250, 237, 238}, {250, 4, 1, 239, 240}};
    AVSubtitleRect r = {
        .type = SUBTITLE_BITMAP, .x = 1, .y = 1, .w = 3, .h = 2,
        .data = {pixels[0], (uint8_t *)palette}, .linesize = {sizeof(pixels[0])}
    };
    memset(dest, 0x5a, sizeof(dest));
    memcpy(expected, dest, sizeof(expected));
    for (int y = 0; y < r.h; y++)
        for (int x = 0; x < r.w; x++)
            expected[1 + y][1 + x] = palette[pixels[y][x]];
    sub2video_copy_rect((uint8_t *)dest, sizeof(dest[0]), 5, 4, &r);
    if (memcmp(dest, expected, sizeof(dest))) return 1;

    /* The right edge crosses the active width but still fits the row pitch. */
    r.x = 4;
    sub2video_copy_rect((uint8_t *)dest, sizeof(dest[0]), 5, 4, &r);
    if (memcmp(dest, expected, sizeof(dest))) return 1;
    r.x = 1;
    r.y = -1;
    sub2video_copy_rect((uint8_t *)dest, sizeof(dest[0]), 5, 4, &r);
    if (memcmp(dest, expected, sizeof(dest))) return 1;
    fwrite(dest, sizeof(dest), 1, stdout);
    return 0;
}

static int send_frames(InputFilterPriv *input, int video, AVFrame *frame)
{
    for (int n = 0; n < 5; n++) {
        int ret;
        frame->format = input->format;
        frame->time_base = input->time_base;
        if (video) {
            frame->pts = n;
            frame->width = input->width;
            frame->height = input->height;
            frame->duration = 1;
        } else {
            frame->pts = 64 * n;
            frame->nb_samples = frame->duration = 64;
            frame->sample_rate = input->sample_rate;
            av_channel_layout_default(&frame->ch_layout, 2);
        }
        if ((ret = av_frame_get_buffer(frame, 0)) < 0) return ret;
        if (video) {
            for (int y = 0; y < frame->height; y++)
                for (int x = 0; x < frame->width * 3; x++)
                    frame->data[0][y * frame->linesize[0] + x] = 47 * n + 11 * y + 3 * x;
        } else {
            for (int i = 0; i < 4 * frame->nb_samples; i++) frame->data[0][i] = 31 * n + 13 * i;
        }
        ret = av_buffersrc_add_frame_flags(input->ifilter.filter, frame, AV_BUFFERSRC_FLAG_PUSH);
        av_frame_unref(frame);
        if (ret == AVERROR_EOF) break;
        if (ret < 0) return ret;
    }
    return av_buffersrc_add_frame_flags(input->ifilter.filter, NULL, AV_BUFFERSRC_FLAG_PUSH);
}

static int pad_case(enum PadCase mode)
{
    FilterGraphPriv fg = {0};
    InputFilterPriv ip = {0};
    OutputFilterPriv op = {0};
    AVFilterInOut input = {0}, output = {0};
    AVFilterContext *middle = NULL;
    AVFilterGraph *graph = avfilter_graph_alloc();
    AVFrame *frame = av_frame_alloc();
    enum AVSampleFormat fmts[] = {AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S32, AV_SAMPLE_FMT_NONE};
    enum AVPixelFormat pix[] = {AV_PIX_FMT_RGB24, AV_PIX_FMT_RGBA, AV_PIX_FMT_NONE};
    int rates[] = {48000, 44100, 0};
    AVChannelLayout layouts[] = {AV_CHANNEL_LAYOUT_STEREO, AV_CHANNEL_LAYOUT_MONO, {0}};
    char name[] = "fixture";
    int video = mode >= OUTPUT_ROTATE, ret;
    graph->nb_threads = 1;
    fg.fg.class = &fg_class;
    fg.fg.index = 4;
    ip.ifilter.graph = op.ofilter.graph = &fg.fg;
    ip.type_src = ip.ifilter.type = op.ofilter.type = video ? AVMEDIA_TYPE_VIDEO : AVMEDIA_TYPE_AUDIO;
    ip.opts.name = (uint8_t *)name;
    op.ofilter.output_name = name;
    op.ofilter.class = &ofilter_class;
    ip.opts.trim_start_us = op.trim_start_us = AV_NOPTS_VALUE;
    ip.opts.trim_end_us = op.trim_duration_us = INT64_MAX;
    if (video) {
        ip.format = AV_PIX_FMT_RGB24;
        ip.width = 16;
        ip.height = 12;
        ip.time_base = (AVRational){1, 5};
        ip.opts.framerate = (AVRational){5, 1};
        ip.color_space = op.color_space = AVCOL_SPC_UNSPECIFIED;
        ip.color_range = op.color_range = AVCOL_RANGE_UNSPECIFIED;
        ip.alpha_mode = op.alpha_mode = AVALPHA_MODE_UNSPECIFIED;
        op.format = AV_PIX_FMT_NONE;
        op.pix_fmts = pix;
        if (mode == OUTPUT_ROTATE) {
            op.flags = OFILTER_FLAG_CROP | OFILTER_FLAG_AUTOROTATE;
            op.crop_left = op.crop_right = 2;
            op.crop_top = 1;
            op.crop_bottom = 3;
            av_display_rotation_set(op.displaymatrix, 90.0);
        } else if (mode == INPUT_SCALE) {
            ip.opts.flags = IFILTER_FLAG_CROP | IFILTER_FLAG_AUTOROTATE;
            ip.opts.crop_left = 1;
            ip.opts.crop_right = 3;
            av_display_rotation_set(ip.displaymatrix, 180.0);
            op.flags = OFILTER_FLAG_AUTOSCALE;
            op.width = 4;
            op.height = 8;
            av_dict_set(&op.sws_opts, "flags", "neighbor", 0);
        } else {
            op.flags = OFILTER_FLAG_AUTOROTATE;
            av_display_rotation_set(op.displaymatrix, 0.0);
            av_display_matrix_flip(op.displaymatrix, 0, 1);
        }
    } else {
        ip.format = AV_SAMPLE_FMT_S16;
        ip.sample_rate = 48000;
        ip.time_base = (AVRational){1, 48000};
        av_channel_layout_default(&ip.ch_layout, 2);
        op.format = AV_SAMPLE_FMT_NONE;
        op.sample_fmts = fmts;
        op.sample_rates = rates;
        op.ch_layouts = layouts;
        if (mode == AUDIO_SELECTED) {
            op.format = AV_SAMPLE_FMT_S16;
            op.sample_rate = 48000;
            av_channel_layout_default(&op.ch_layout, 2);
            op.trim_start_us = 1000;
            op.trim_duration_us = 2000;
        } else if (mode == AUDIO_UNSPECIFIED) {
            ip.ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
            ip.opts.trim_start_us = 500;
            ip.opts.trim_end_us = 3000;
        } else if (mode == AUDIO_EMPTY_LIST) {
            op.sample_fmts = &fmts[2];
        }
    }
    ret = avfilter_graph_create_filter(&middle, avfilter_get_by_name(video ? "null" : "anull"),
                                       "pass", NULL, NULL, graph);
    if (ret < 0) goto done;
    input.filter_ctx = output.filter_ctx = middle;
    ret = configure_input_filter(&fg.fg, graph, &ip.ifilter, &input);
    if (ret < 0) goto done;
    ret = configure_output_filter(&fg, graph, &op.ofilter, &output);
    if (ret < 0) goto done;
    ret = avfilter_graph_config(graph, NULL);
    if (ret < 0) goto done;
    for (unsigned i = 0; i < graph->nb_filters; i++)
        printf("node %s %s\n", graph->filters[i]->name, graph->filters[i]->filter->name);
    ret = send_frames(&ip, video, frame);
    if (ret < 0 && ret != AVERROR_EOF) goto done;
    while ((ret = av_buffersink_get_frame(op.ofilter.filter, frame)) >= 0) {
        printf("frame %"PRId64" %d %d %d\n", frame->pts, frame->width, frame->height, frame->nb_samples);
        if (video) {
            for (int y = 0; y < frame->height; y++)
                fwrite(frame->data[0] + y * frame->linesize[0], 1, frame->width * 3, stdout);
        } else {
            fwrite(frame->data[0], 1, frame->nb_samples * 4, stdout);
        }
        av_frame_unref(frame);
    }
    if (ret == AVERROR_EOF) ret = 0;
done:
    printf("status %d\n", ret);
    av_channel_layout_uninit(&op.ch_layout);
    av_channel_layout_uninit(&ip.ch_layout);
    av_dict_free(&op.sws_opts);
    av_frame_free(&frame);
    avfilter_graph_free(&graph);
    return ret;
}

int main(int argc, char **argv)
{
    enum PadCase mode = atoi(argv[1]);
    if (mode == SUBTITLE_RECT) return rectangle();
    int ret = pad_case(mode);
    return mode == AUDIO_EMPTY_LIST ? ret != AVERROR(EINVAL) : ret != 0;
}
