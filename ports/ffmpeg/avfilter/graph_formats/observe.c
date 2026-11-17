/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavfilter/filters.h"
#include "libavfilter/formats.h"
#include "libavutil/mem.h"

static void formats(AVFilterFormats **slot)
{
    AVFilterFormats *f = *slot;
    if (!f) {
        printf(" -");
        return;
    }
    printf(" %u:", f->refcount);
    for (unsigned i = 0; i < f->nb_formats; i++)
        printf("%d,", f->formats[i]);
}

static void config(AVFilterFormatsConfig *c)
{
    formats(&c->formats);
    formats(&c->samplerates);
    formats(&c->color_spaces);
    formats(&c->color_ranges);
    formats(&c->alpha_modes);
    if (c->channel_layouts)
        printf(" %u:%d/%d/%u", c->channel_layouts->refcount, c->channel_layouts->all_counts,
               c->channel_layouts->all_layouts, c->channel_layouts->nb_channel_layouts);
    else
        printf(" -");
    putchar('\n');
}

static void clear(AVFilterFormatsConfig *c)
{
    ff_formats_unref(&c->formats);
    ff_formats_unref(&c->samplerates);
    ff_formats_unref(&c->color_spaces);
    ff_formats_unref(&c->color_ranges);
    ff_formats_unref(&c->alpha_modes);
    ff_channel_layouts_unref(&c->channel_layouts);
}

static void connectors(int explicit_cfg, size_t limit)
{
    AVFilterLink links[4] = { { .type = AVMEDIA_TYPE_AUDIO }, { .type = AVMEDIA_TYPE_VIDEO },
                              { .type = AVMEDIA_TYPE_AUDIO }, { .type = AVMEDIA_TYPE_VIDEO } };
    AVFilterLink *inputs[] = { &links[0], &links[1], NULL };
    AVFilterLink *outputs[] = { &links[2], &links[3] };
    AVFilterContext ctx = { .inputs = inputs, .outputs = outputs, .nb_inputs = 3, .nb_outputs = 2 };
    AVFilterFormatsConfig extra[5] = { 0 };
    AVFilterFormatsConfig *in[] = { &extra[0], &extra[1], &extra[2] }, *out[] = { &extra[3], &extra[4] };
    AVFilterFormatsConfig *first = explicit_cfg ? in[0] : &links[0].outcfg;
    int invalid, common, rates, layouts, ranges, spaces, alpha;
    AVFilterFormats *list = ff_make_formats_list_singleton(53);
    if (ff_formats_ref(ff_make_formats_list_singleton(37), &first->formats) < 0)
        exit(1);
    av_max_alloc(limit);
    if (explicit_cfg) {
        invalid = ff_set_common_formats2(&ctx, in, out, NULL);
        /* A wildcard explicit config binds even an unconnected pad. */
        common = ff_set_common_formats2(&ctx, in, out, list);
        ctx.nb_inputs = 2;
        rates = ff_set_common_all_samplerates2(&ctx, in, out);
        layouts = ff_set_common_all_channel_counts2(&ctx, in, out);
        spaces = ff_set_common_all_color_spaces2(&ctx, in, out);
        ranges = ff_set_common_all_color_ranges2(&ctx, in, out);
        alpha = ff_set_common_all_alpha_modes2(&ctx, in, out);
    } else {
        invalid = ff_set_common_formats(&ctx, NULL);
        common = ff_set_common_formats(&ctx, list);
        rates = ff_set_common_all_samplerates(&ctx);
        layouts = ff_set_common_all_channel_counts(&ctx);
        spaces = ff_set_common_all_color_spaces(&ctx);
        ranges = ff_set_common_all_color_ranges(&ctx);
        alpha = ff_set_common_all_alpha_modes(&ctx);
    }
    av_max_alloc(INT_MAX);
    printf("connect %d %zu: %d %d %d %d %d %d %d\n", explicit_cfg, limit, invalid, common,
           rates, layouts, spaces, ranges, alpha);
    for (int i = 0; i < 5; i++) config(&extra[i]);
    for (int i = 0; i < 4; i++) config(i < 2 ? &links[i].outcfg : &links[i].incfg);
    for (int i = 0; i < 5; i++) clear(&extra[i]);
    for (int i = 0; i < 4; i++) clear(i < 2 ? &links[i].outcfg : &links[i].incfg);
}

static void query(int state, int mask, int audio, size_t limit)
{
    static const enum AVPixelFormat pixels[] = { AV_PIX_FMT_RGB24, AV_PIX_FMT_GRAY8, AV_PIX_FMT_NONE };
    static const enum AVSampleFormat samples[] = { AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_S32, AV_SAMPLE_FMT_NONE };
    FFFilter f = { .formats_state = state };
    AVFilterLink in = { .type = audio ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO };
    AVFilterLink out = { .type = audio ? AVMEDIA_TYPE_VIDEO : AVMEDIA_TYPE_AUDIO };
    AVFilterLink *inputs[] = { &in }, *outputs[] = { &out };
    AVFilterContext ctx = { .filter = &f.p, .inputs = inputs, .nb_inputs = !!(mask & 1),
                            .outputs = outputs, .nb_outputs = !!(mask & 2) };
    int ret;
    switch (state) {
    case FF_FILTER_FORMATS_PIXFMT_LIST: f.formats.pixels_list = pixels; break;
    case FF_FILTER_FORMATS_SAMPLEFMTS_LIST: f.formats.samples_list = samples; break;
    case FF_FILTER_FORMATS_SINGLE_PIXFMT: f.formats.pix_fmt = AV_PIX_FMT_RGBA; break;
    case FF_FILTER_FORMATS_SINGLE_SAMPLEFMT: f.formats.sample_fmt = AV_SAMPLE_FMT_DBLP; break;
    }
    av_max_alloc(limit);
    ret = ff_default_query_formats(&ctx);
    av_max_alloc(INT_MAX);
    printf("default %d %d %d %zu: %d\n", state, mask, audio, limit, ret);
    config(&in.outcfg);
    config(&out.incfg);
    clear(&in.outcfg);
    clear(&out.incfg);
}

int main(void)
{
    static const size_t limits[] = { 0, sizeof(void *), 2*sizeof(void *), 32, 64, INT_MAX };
    for (size_t i = 0; i < sizeof(limits)/sizeof(*limits); i++) {
        connectors(0, limits[i]);
        connectors(1, limits[i]);
        for (int state = 0; state <= FF_FILTER_FORMATS_SINGLE_SAMPLEFMT; state++)
            for (int mask = 0; mask < 4; mask++)
                for (int audio = 0; audio < 2; audio++)
                    query(state, mask, audio, limits[i]);
    }
    return 0;
}
