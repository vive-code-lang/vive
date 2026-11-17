/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/formats.h"
#include "libavutil/bprint.h"
#include "libavutil/pixfmt.h"
#include "libavutil/samplefmt.h"

static const AVFilterFormatsMerger *merger(int type, int index)
{
    AVFilterLink link = { .type = type };
    const AVFilterNegotiation *n = ff_filter_get_negotiation(&link);
    return n ? n->mergers + index : NULL;
}

static void show(const AVFilterFormatsMerger *m, const void *list)
{
    AVBPrint b;
    av_bprint_init(&b, 0, AV_BPRINT_SIZE_UNLIMITED);
    m->print_list(&b, list);
    printf("[%s]", b.str);
    av_bprint_finalize(&b, NULL);
}

static void numeric(int type, int id, const int *choices, unsigned width, unsigned left,
                    unsigned right, int execute)
{
    const AVFilterFormatsMerger *m = merger(type, id);
    int x[12], y[12], nx = 0, ny = 0;
    for (unsigned i = 0; i < width; ++i) {
        if (left & (1u << i)) x[nx++] = choices[i];
        if (right & (1u << i)) y[ny++] = choices[width - i - 1];
    }
    x[nx] = y[ny] = -1;
    AVFilterFormats *a = NULL, *b = NULL, *other = NULL;
    if (ff_formats_ref(ff_make_format_list(x), &a) < 0 ||
        ff_formats_ref(ff_make_format_list(y), &b) < 0 ||
        ff_formats_ref(a, &other) < 0)
        abort();
    int rc = execute ? m->merge(a, b) : m->can_merge(a, b);
    printf("number %d %d %u %u %d %d %d %d %u %u ", type,id,left,right,execute,rc,a==b,a==other,a->refcount,b->refcount);
    show(m,a);
    show(m,b);
    putchar('\n');
    ff_formats_unref(&a);
    ff_formats_unref(&b);
    ff_formats_unref(&other);
}

static AVFilterChannelLayouts *layouts(int kind)
{
    if (kind == 0) return ff_all_channel_counts();
    if (kind == 1) return ff_all_channel_layouts();
    AVChannelLayout x[5] = {0};
    switch (kind) {
    case 2: x[0] = (AVChannelLayout) AV_CHANNEL_LAYOUT_MONO; x[1] = (AVChannelLayout) AV_CHANNEL_LAYOUT_STEREO; break;
    case 3: x[0] = (AVChannelLayout) AV_CHANNEL_LAYOUT_STEREO; x[1] = (AVChannelLayout) AV_CHANNEL_LAYOUT_SURROUND; break;
    case 4: x[0] = FF_COUNT2LAYOUT(1); x[1] = FF_COUNT2LAYOUT(2); break;
    case 5: x[0] = FF_COUNT2LAYOUT(6); x[1] = (AVChannelLayout) AV_CHANNEL_LAYOUT_STEREO; break;
    case 6: x[0] = (AVChannelLayout) AV_CHANNEL_LAYOUT_SURROUND; x[1] = FF_COUNT2LAYOUT(2); break;
    case 7:
        if (av_channel_layout_from_string(&x[0], "FR+FL") < 0) abort();
        x[1] = FF_COUNT2LAYOUT(4);
        break;
    case 8: x[0] = (AVChannelLayout) AV_CHANNEL_LAYOUT_5POINT1; break;
    }
    AVFilterChannelLayouts *out = ff_make_channel_layout_list(x);
    for (unsigned i=0; i<5; ++i) av_channel_layout_uninit(&x[i]);
    return out;
}

static void channels(int l, int r, int execute)
{
    const AVFilterFormatsMerger *m = merger(AVMEDIA_TYPE_AUDIO,0);
    AVFilterChannelLayouts *a = NULL, *b = NULL, *other = NULL;
    if (ff_channel_layouts_ref(layouts(l),&a) < 0 ||
        ff_channel_layouts_ref(layouts(r),&b) < 0 ||
        ff_channel_layouts_ref(b,&other) < 0)
        abort();
    int rc = execute ? m->merge(a,b) : m->can_merge(a,b);
    printf("layout %d %d %d %d %d %d %u %u ",l,r,execute,rc,a==b,b==other,a->refcount,b->refcount);
    show(m,a);
    show(m,b);
    putchar('\n');
    ff_channel_layouts_unref(&a);
    ff_channel_layouts_unref(&b);
    ff_channel_layouts_unref(&other);
}

int main(void)
{
    const int pixels[] = {AV_PIX_FMT_GRAY8,AV_PIX_FMT_YUV420P,AV_PIX_FMT_RGB24,AV_PIX_FMT_RGBA,AV_PIX_FMT_YA8};
    const int samples[] = {AV_SAMPLE_FMT_FLT,AV_SAMPLE_FMT_S16P,AV_SAMPLE_FMT_DBL};
    const int rates[] = {8000,44100,48000};
    const int spaces[] = {AVCOL_SPC_RGB,AVCOL_SPC_BT709,AVCOL_SPC_BT2020_NCL};
    const int ranges[] = {AVCOL_RANGE_UNSPECIFIED,AVCOL_RANGE_MPEG,AVCOL_RANGE_JPEG};
    const int alpha[] = {AVALPHA_MODE_UNSPECIFIED,AVALPHA_MODE_PREMULTIPLIED,AVALPHA_MODE_STRAIGHT};
    setvbuf(stdout,NULL,_IONBF,0);
    av_log_set_level(AV_LOG_QUIET);
    if (merger(AVMEDIA_TYPE_DATA,0) != NULL) return 1;
    for (int op=0;op<2;++op) {
        for (int l=0;l<32;++l) for (int r=0;r<32;++r)
            numeric(AVMEDIA_TYPE_VIDEO,0,pixels,5,l,r,op);
        for (int l=0;l<8;++l) for (int r=0;r<8;++r) {
            numeric(AVMEDIA_TYPE_AUDIO,2,samples,3,l,r,op);
            numeric(AVMEDIA_TYPE_AUDIO,1,rates,3,l,r,op);
            numeric(AVMEDIA_TYPE_VIDEO,1,spaces,3,l,r,op);
            numeric(AVMEDIA_TYPE_VIDEO,2,ranges,3,l,r,op);
            numeric(AVMEDIA_TYPE_VIDEO,3,alpha,3,l,r,op);
        }
        for (int l=0;l<9;++l) for(int r=0;r<9;++r) channels(l,r,op);
    }
    for (int i=0; i<9;++i) {
        AVFilterChannelLayouts *f=layouts(i);
        printf("valid-layout %d %d\n",i,ff_formats_check_channel_layouts(NULL,f));
        ff_channel_layouts_unref(&f);
    }
    AVChannelLayout redundant[] = {AV_CHANNEL_LAYOUT_STEREO, FF_COUNT2LAYOUT(2), {0}};
    AVFilterChannelLayouts *bad = ff_make_channel_layout_list(redundant);
    printf("redundant-layout %d\n",ff_formats_check_channel_layouts(NULL,bad));
    ff_channel_layouts_unref(&bad);
    const int inputs[][4]={{-1},{1,-1},{1,1,-1},{AVCOL_SPC_RESERVED,-1},{1,3,-1}};
    for (unsigned i=0;i<5;++i) {
        AVFilterFormats *f=ff_make_format_list(inputs[i]);
        printf("valid-numbers %u %d %d %d %d %d %d\n",i,ff_formats_check_pixel_formats(NULL,f),
               ff_formats_check_sample_formats(NULL,f),ff_formats_check_sample_rates(NULL,f),
               ff_formats_check_color_spaces(NULL,f),ff_formats_check_color_ranges(NULL,f),
               ff_formats_check_alpha_modes(NULL,f));
        ff_formats_unref(&f);
    }
    return 0;
}
