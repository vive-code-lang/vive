/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/channel_layout.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/filters.h"
#include "libavfilter/formats.h"

static void numbers(const char *label, AVFilterFormats *list)
{
    printf("%s", label);
    if (!list) {
        puts(" null");
        return;
    }
    printf(" %u", list->nb_formats);
    for (unsigned i = 0; i < list->nb_formats; i++)
        printf(" %d", list->formats[i]);
    puts("");
    ff_formats_unref(&list);
    av_assert0(!list);
}

static void catalogs(void)
{
    int values[] = { -2, INT_MIN, 0, INT_MAX, -1, 8 };
    enum AVSampleFormat audio[] = { AV_SAMPLE_FMT_S64P, AV_SAMPLE_FMT_U8, AV_SAMPLE_FMT_NONE };
    enum AVPixelFormat video[] = { AV_PIX_FMT_RGB24, AV_PIX_FMT_NV12, AV_PIX_FMT_NONE, AV_PIX_FMT_YUV420P };
    const unsigned masks[] = {0, AV_PIX_FMT_FLAG_HWACCEL, AV_PIX_FMT_FLAG_PLANAR,
                              FF_PIX_FMT_FLAG_SW_FLAT_SUB, AV_PIX_FMT_FLAG_RGB, UINT_MAX};
    numbers("numbers", ff_make_format_list(values));
    numbers("sample", ff_make_sample_format_list(audio));
    numbers("pixel", ff_make_pixel_format_list(video));
    numbers("null source", ff_make_format_list(NULL));
    numbers("sentinel first", ff_make_format_list(values + 4));
    numbers("singleton", ff_make_formats_list_singleton(-2));
    numbers("singleton sentinel", ff_make_formats_list_singleton(-1));
    printf("membership %d %d %d %d\n", ff_pixfmt_is_in(AV_PIX_FMT_RGB24, video),
           ff_pixfmt_is_in(AV_PIX_FMT_NV12, video), ff_pixfmt_is_in(AV_PIX_FMT_YUV420P, video),
           ff_pixfmt_is_in(AV_PIX_FMT_NONE, video));
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(masks); i++)
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(masks); j++)
            numbers("pixel flags", ff_formats_pixdesc_filter(masks[i], masks[j]));
    numbers("video", ff_all_formats(AVMEDIA_TYPE_VIDEO));
    numbers("audio", ff_all_formats(AVMEDIA_TYPE_AUDIO));
    numbers("subtitle", ff_all_formats(AVMEDIA_TYPE_SUBTITLE));
    numbers("planar", ff_planar_sample_fmts());
    numbers("rates", ff_all_samplerates());
    numbers("spaces", ff_all_color_spaces());
    numbers("ranges", ff_all_color_ranges());
    numbers("alpha", ff_all_alpha_modes());
    for (int i = 0; i < 3; i++) {
        AVFilterChannelLayouts *l = i == 0 ? ff_make_channel_layout_list(NULL) :
                                    i == 1 ? ff_all_channel_layouts() : ff_all_channel_counts();
        av_assert0(l);
        printf("wildcard %d %d %d\n", l->nb_channel_layouts, l->all_layouts, l->all_counts);
        ff_channel_layouts_unref(&l);
    }
}

static void format_refs(void)
{
    AVFilterFormats *fresh = ff_all_samplerates(), *a = NULL, *b = NULL, *c = NULL, *moved = NULL;
    av_assert0(fresh && ff_formats_ref(fresh, &a) == 0 &&
               ff_formats_ref(fresh, &b) == 0 && ff_formats_ref(fresh, &c) == 0);
    ff_formats_unref(&b);
    ff_formats_changeref(&c, &moved);
    printf("shifted %u %d %d %d %d\n", a->refcount, a->refs[0] == &a, a->refs[1] == &moved, !b, !c);
    ff_formats_changeref(&fresh, &b);
    av_assert0(!b && fresh == a);
    ff_formats_unref(&fresh);
    av_assert0(!fresh && a->refcount == 2 && moved == a);
    av_assert0(ff_add_format(&a, INT64_C(0x12345678ffffeeee)) == 0);
    printf("narrowed %d\n", moved->formats[0]);
    av_max_alloc(1);
    printf("grow refused %d\n", ff_add_format(&a, 42));
    printf("tracked survivor %d %u %d\n", !a, moved->refcount, moved->refs[0] == &moved);
    printf("ref refused %d\n", ff_formats_ref(moved, &b));
    printf("survivor %u %d %u\n", moved->refcount, !b, moved->nb_formats);
    av_max_alloc(INT_MAX);
    ff_formats_unref(&moved);
    ff_formats_unref(&moved);
    printf("null ref %d\n", ff_formats_ref(NULL, &b));
    fresh = ff_all_samplerates();
    av_max_alloc(1);
    printf("unowned ref refused %d\n", ff_formats_ref(fresh, &b));
    printf("new refused %d\n", ff_add_format(&b, 3));
    av_max_alloc(INT_MAX);
    av_assert0(!b);
    for (unsigned limit = 1; limit <= 128; limit *= 2) {
        int many[33];
        for (int i = 0; i < 32; i++) many[i] = i;
        many[32] = -1;
        av_max_alloc(limit);
        numbers("limited list", ff_make_format_list(many));
        numbers("limited video", ff_formats_pixdesc_filter(0, 0));
        numbers("limited color", ff_all_color_spaces());
        numbers("limited audio", ff_all_formats(AVMEDIA_TYPE_AUDIO));
        av_max_alloc(INT_MAX);
    }
}

static void layouts(void)
{
    AVChannelLayout src[4] = { AV_CHANNEL_LAYOUT_STEREO, {0}, FF_COUNT2LAYOUT(3), {0} };
    AVFilterChannelLayouts *a = NULL, *b = NULL, *c = NULL, *list;
    av_assert0(av_channel_layout_custom_init(&src[1], 16) == 0);
    src[1].u.map[0].id = AV_CHAN_FRONT_LEFT;
    strcpy(src[1].u.map[0].name, "custom");
    list = ff_make_channel_layout_list(src);
    av_assert0(list && list->nb_channel_layouts == 3 && list->channel_layouts[1].u.map != src[1].u.map);
    av_assert0(ff_channel_layouts_ref(list, &a) == 0 && ff_channel_layouts_ref(list, &b) == 0);
    strcpy(src[1].u.map[0].name, "changed");
    av_assert0(ff_add_channel_layout(&a, &src[1]) == 0);
    printf("layout copies %d %s %s %d\n", b->nb_channel_layouts, b->channel_layouts[1].u.map[0].name,
           b->channel_layouts[3].u.map[0].name, b->channel_layouts[3].u.map != src[1].u.map);
    ff_channel_layouts_changeref(&a, &c);
    printf("layout move %d %d %d\n", !a, b->refs[0] == &c, b->refs[1] == &b);
    av_max_alloc(1);
    printf("layout grow refused %d\n", ff_add_channel_layout(&c, &src[0]));
    printf("layout survivor %d %d %u %d\n", !c, b->nb_channel_layouts, b->refcount, b->refs[0] == &b);
    printf("layout ref refused %d\n", ff_channel_layouts_ref(b, &a));
    av_max_alloc(INT_MAX);
    ff_channel_layouts_unref(&b);
    av_assert0(!a && !b);
    AVChannelLayout partial[3] = {{0}, src[1], {0}};
    av_assert0(av_channel_layout_custom_init(&partial[0], 1) == 0);
    av_max_alloc(sizeof(AVChannelLayout) * 3);
    list = ff_make_channel_layout_list(partial);
    printf("layout constructor copy refused %d\n", !list);
    av_assert0(!list);
    av_assert0(ff_add_channel_layout(&a, &src[0]) == 0);
    printf("layout append copy refused %d\n", ff_add_channel_layout(&a, &src[1]));
    av_assert0(a && a->nb_channel_layouts == 1);
    printf("old layout %d %d\n", a->nb_channel_layouts, a->channel_layouts[0].nb_channels);
    av_max_alloc(INT_MAX);
    av_assert0(ff_add_channel_layout(&a, &src[1]) == 0);
    printf("layout retry %d %s\n", a->nb_channel_layouts, a->channel_layouts[1].u.map[0].name);
    ff_channel_layouts_unref(&a);
    av_channel_layout_uninit(&partial[0]);
    av_channel_layout_uninit(&src[1]);
}

static void graph(const char *description, const char *sink_name, int convert, int success)
{
    AVFilterGraph *g = avfilter_graph_alloc();
    AVFilterContext *sink = NULL;
    AVFrame *frame = av_frame_alloc();
    av_assert0(g && frame);
    g->nb_threads = 1;
    if (!convert) avfilter_graph_set_auto_convert(g, AVFILTER_AUTO_CONVERT_NONE);
    av_assert0(avfilter_graph_parse_ptr(g, description, NULL, NULL, NULL) == 0);
    int rc = avfilter_graph_config(g, NULL);
    printf("graph %s %d %d\n", description, convert, rc);
    av_assert0((rc == 0) == success);
    if (success) {
        for (unsigned i = 0; i < g->nb_filters; i++) {
            AVFilterContext *ctx = g->filters[i];
            if (!strcmp(ctx->filter->name, sink_name)) sink = ctx;
            for (unsigned j = 0; j < ctx->nb_outputs; j++) {
                AVFilterLink *link = ctx->outputs[j];
                printf("link %s %d %d %d %d %d %d %d %d\n", ctx->filter->name, link->type, link->format,
                       link->w, link->h, link->sample_rate, link->ch_layout.nb_channels,
                       link->colorspace, link->color_range);
            }
        }
        av_assert0(sink && av_buffersink_get_frame(sink, frame) == 0);
        printf("frame %"PRId64" %d %d %d %d\n", frame->pts, frame->format, frame->width, frame->height, frame->nb_samples);
        if (frame->nb_samples) {
            int bytes = frame->nb_samples * av_get_bytes_per_sample(frame->format);
            int planar = av_sample_fmt_is_planar(frame->format);
            int planes = planar ? frame->ch_layout.nb_channels : 1;
            if (!planar) bytes *= frame->ch_layout.nb_channels;
            for (int p = 0; p < planes; p++)
                for (int i = 0; i < bytes; i++) printf("%02x", frame->extended_data[p][i]);
        } else {
            av_assert0(frame->format == AV_PIX_FMT_RGB24);
            for (int y = 0; y < frame->height; y++)
                for (int x = 0; x < 3 * frame->width; x++) printf("%02x", frame->data[0][y * frame->linesize[0] + x]);
        }
        puts("");
    }
    av_frame_free(&frame);
    avfilter_graph_free(&g);
}

int main(void)
{
    catalogs();
    format_refs();
    layouts();
    const char *video = "testsrc2=size=16x16,format=yuv420p,format=rgb24,buffersink";
    const char *audio = "sine=sample_rate=8000:samples_per_frame=64,aformat=sample_fmts=fltp:sample_rates=16000:channel_layouts=stereo,abuffersink";
    graph(video, "buffersink", 1, 1);
    graph(video, "buffersink", 0, 0);
    graph(audio, "abuffersink", 1, 1);
    graph(audio, "abuffersink", 0, 0);
    return 0;
}
