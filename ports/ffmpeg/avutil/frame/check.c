/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#undef NDEBUG
#include <assert.h>

static AVFrame *video(enum AVPixelFormat fmt, int w, int h, int align)
{
    AVFrame *f = av_frame_alloc();
    assert(f && f->format == -1 && f->pts == AV_NOPTS_VALUE && f->time_base.den == 1);
    f->format = fmt; f->width = w; f->height = h;
    assert(av_frame_get_buffer(f, align) == 0);
    return f;
}

static void crops(void)
{
    const enum AVPixelFormat formats[] = {AV_PIX_FMT_GRAY8, AV_PIX_FMT_YUV420P,
        AV_PIX_FMT_NV12, AV_PIX_FMT_RGBA, AV_PIX_FMT_GBRP16LE, AV_PIX_FMT_PAL8, AV_PIX_FMT_MONOWHITE};
    const size_t boxes[][4] = {{1,1,0,0},{4,0,1,1},{17,4,2,2},{0,8,1,1},
        {32,0,2,0},{65,0,0,0},{INT_MAX,1,1,1}};
    const int alignments[] = {0,1,3,16,32,64};
    for (size_t k = 0; k < sizeof(formats)/sizeof(*formats); k++)
        for (size_t a = 0; a < sizeof(alignments)/sizeof(*alignments); a++)
            for (size_t c = 0; c < sizeof(boxes)/sizeof(*boxes); c++)
                for (int flags = 0; flags <= AV_FRAME_CROP_UNALIGNED; flags += AV_FRAME_CROP_UNALIGNED) {
                    AVFrame *f = video(formats[k], 65, 35, alignments[a]);
                    uint8_t *before[4];
                    memcpy(before, f->data, sizeof(before));
                    for (int i = 0; i < 4; i++)
                        assert(av_frame_get_plane_buffer(f, i) == (before[i] ? f->buf[0] : NULL));
                    f->crop_left=boxes[c][0]; f->crop_top=boxes[c][1];
                    f->crop_right=boxes[c][2]; f->crop_bottom=boxes[c][3];
                    int rc = av_frame_apply_cropping(f, flags);
                    printf("crop %u %d %zu %d %d %d %d %zu %zu %zu %zu %zu", formats[k], alignments[a],
                           c, flags, rc, f->width, f->height, f->crop_left, f->crop_top,
                           f->crop_right, f->crop_bottom, f->buf[0]->size);
                    for (int i = 0; i < 4; i++)
                        printf(" %d %td", f->linesize[i], before[i] ? f->data[i]-before[i] : 0);
                    putchar('\n');
                    av_frame_free(&f);
                }
}

static void audio(int channels, enum AVSampleFormat fmt, int alignment)
{
    AVFrame *f = av_frame_alloc(), *copy, *moved = av_frame_alloc();
    const int planes = av_sample_fmt_is_planar(fmt) ? channels : 1;
    const int bytes = av_get_bytes_per_sample(fmt);
    const int active = 39 * bytes * channels / planes;
    f->format = fmt; f->nb_samples = 39; f->sample_rate = 48000; f->pts = 91;
    av_channel_layout_default(&f->ch_layout, channels);
    assert(av_frame_get_buffer(f, alignment) == 0 && av_frame_is_writable(f));
    assert(!av_frame_get_plane_buffer(f,-1) && !av_frame_get_plane_buffer(f,planes));
    for (int i = 0; i < planes; i++) {
        AVBufferRef *r = i < AV_NUM_DATA_POINTERS ? f->buf[i] : f->extended_buf[i-AV_NUM_DATA_POINTERS];
        assert(av_frame_get_plane_buffer(f, i) == r);
        memset(f->extended_data[i], 23+i, active);
    }
    AVFrameSideData *s = av_frame_new_side_data(f, AV_FRAME_DATA_A53_CC, 5);
    memcpy(s->data, "cells", 5);
    av_dict_set(&s->metadata, "source", "audio", 0);
    av_dict_set(&f->metadata, "title", "fixture", 0);
    copy = av_frame_clone(f);
    assert(copy && !av_frame_is_writable(f) && !av_frame_is_writable(copy));
    assert(av_frame_get_side_data(copy, AV_FRAME_DATA_A53_CC)->data == s->data);
    assert(av_frame_make_writable(copy) == 0 && av_frame_is_writable(copy) && av_frame_is_writable(f));
    assert(copy->pts == 91 && copy->sample_rate == 48000);
    AVFrameSideData *deep = av_frame_get_side_data(copy, AV_FRAME_DATA_A53_CC);
    assert(deep && deep->data != s->data && !memcmp(deep->data, s->data, 5));
    assert(!strcmp(av_dict_get(deep->metadata, "source", NULL, 0)->value,"audio"));
    assert(copy->nb_extended_buf == (planes > AV_NUM_DATA_POINTERS ? planes-AV_NUM_DATA_POINTERS : 0));
    av_frame_move_ref(moved, copy);
    assert(copy->format == -1 && moved->extended_data != copy->data);
    assert((moved->extended_data == moved->data) == (planes <= AV_NUM_DATA_POINTERS));
    printf("audio %d %d %d %d %d\n",channels,fmt,alignment,f->linesize[0],f->nb_extended_buf);
    for (int i = 0; i < planes; i++) {
        assert(!memcmp(f->extended_data[i],moved->extended_data[i],active));
        fwrite(moved->extended_data[i],1,active,stdout);
    }
    assert(av_frame_replace(copy, moved) == 0 && av_frame_replace(copy, copy) == AVERROR(EINVAL));
    av_frame_remove_side_data(copy, AV_FRAME_DATA_A53_CC);
    assert(!av_frame_get_side_data(copy, AV_FRAME_DATA_A53_CC));
    av_frame_free(&copy); av_frame_unref(f); av_frame_free(&f); av_frame_free(&moved);
}

static void borrowed(void)
{
    AVFrame *src=av_frame_alloc(), *dst=av_frame_alloc();
    uint8_t image[15][29];
    for (int row=0; row<15; row++)
        for (int x=0; x<29; x++) image[row][x]=row*13+x;
    src->format=AV_PIX_FMT_GRAY8; src->width=17; src->height=15;
    src->data[0]=image[14]; src->linesize[0]=-29;
    assert(!av_frame_is_writable(src));
    assert(av_frame_ref(dst,src)==0 && dst->buf[0] && dst->data[0]!=src->data[0]);
    for (int i=0;i<15;i++) fwrite(dst->data[0]+i*dst->linesize[0],1,17,stdout);
    assert(av_frame_replace(dst,src)==0);
    src->crop_top=3; src->crop_left=2;
    assert(av_frame_apply_cropping(src,AV_FRAME_CROP_UNALIGNED)==0);
    assert(src->data[0] == image[11]+2 && src->width==15 && src->height==12);
    av_frame_free(&src); av_frame_free(&dst);
}

static void errors_and_properties(void)
{
    AVFrame *f=av_frame_alloc(), *dst=av_frame_alloc();
    assert(av_frame_get_buffer(f,0)==AVERROR(EINVAL));
    f->format=AV_PIX_FMT_GRAY8; f->width=35; f->height=21;
    av_max_alloc(1);
    assert(av_frame_get_buffer(f,0)==AVERROR(ENOMEM) && f->format==-1);
    av_max_alloc(INT_MAX);
    f->format=AV_PIX_FMT_VAAPI; f->width=35; f->height=21;
    f->crop_left=3; f->crop_top=1; f->crop_bottom=2; f->crop_right=7;
    assert(av_frame_apply_cropping(f,0)==0 && f->width==28 && f->height==19 && f->crop_left==3 && f->crop_top==1);
    assert(av_frame_new_side_data(f,AV_FRAME_DATA_PANSCAN,8));
    AVBufferRef *buf=av_buffer_alloc(5); memset(buf->data,32,5);
    assert(av_frame_new_side_data_from_buf(f,AV_FRAME_DATA_A53_CC,buf));
    assert(av_frame_copy_props(dst,f)==0 && dst->nb_side_data==1 && dst->side_data[0]->data!=buf->data);
    assert(!av_frame_get_side_data(dst,AV_FRAME_DATA_PANSCAN));
    dst->width=f->width; dst->height=f->height;
    assert(av_frame_copy_props(dst,f)==0 && dst->nb_side_data==3 && av_frame_get_side_data(dst,AV_FRAME_DATA_PANSCAN));
    f->format=99999;
    assert(av_frame_apply_cropping(f,0)==AVERROR_BUG);
    av_frame_free(&f); av_frame_free(&dst);
    av_frame_free(NULL); av_frame_unref(NULL);
}

struct Finalizer {
    AVFrame *frame;
    AVBufferRef *held;
    int count;
};

static void detach_during_unref(void *opaque, uint8_t *data)
{
    struct Finalizer *state=opaque;
    AVFrame *f=state->frame;
    assert(f->extended_buf && !f->extended_buf[0]);
    state->held=f->extended_buf[1];
    av_freep(&f->extended_buf);
    f->nb_extended_buf=0;
    state->count++;
    av_free(data);
}

static void attach_during_replace(void *opaque, uint8_t *data)
{
    struct Finalizer *state=opaque;
    AVFrame *f=state->frame;
    assert(!f->extended_buf);
    f->extended_buf=av_calloc(1,sizeof(*f->extended_buf));
    assert(f->extended_buf);
    f->extended_buf[0]=state->held;
    state->held=NULL; f->nb_extended_buf=1;
    state->count++;
    av_free(data);
}

static void callbacks(void)
{
    AVFrame *f=av_frame_alloc();
    struct Finalizer state={.frame=f};
    f->nb_extended_buf=2;
    f->extended_buf=av_calloc(2,sizeof(*f->extended_buf));
    f->extended_buf[0]=av_buffer_create(av_malloc(7),7,detach_during_unref,&state,0);
    f->extended_buf[1]=av_buffer_alloc(11);
    av_frame_unref(f);
    assert(state.count==1 && state.held && state.held->size==11);
    av_buffer_unref(&state.held);
    av_frame_free(&f);

    AVFrame *src=video(AV_PIX_FMT_GRAY8,17,9,0), *dst=av_frame_alloc();
    state=(struct Finalizer){.frame=src,.held=av_buffer_alloc(23)};
    dst->buf[0]=av_buffer_create(av_malloc(7),7,attach_during_replace,&state,0);
    assert(av_frame_replace(dst,src)==0 && state.count==1);
    assert(dst->nb_extended_buf==1 && dst->extended_buf[0]->data==src->extended_buf[0]->data);
    av_frame_free(&src); av_frame_free(&dst);
}

/* After copying a custom channel map, acquiring storage for an unformatted
 * frame fails. Sanitizers can observe the temporary allocation on this path. */
static void bad_layout_owner(void)
{
    AVFrame *f=av_frame_alloc();
    assert(!av_channel_layout_custom_init(&f->ch_layout,2));
    f->ch_layout.u.map[0].id=AV_CHAN_FRONT_LEFT;
    f->ch_layout.u.map[1].id=AV_CHAN_FRONT_RIGHT;
    AVChannelCustom *original=f->ch_layout.u.map;
    f->nb_samples=9;
    assert(av_frame_make_writable(f)==AVERROR(EINVAL));
    assert(f->ch_layout.u.map==original && f->ch_layout.nb_channels==2);
    av_frame_free(&f);
}

static void replace_extended(void)
{
    AVFrame *dst=av_frame_alloc(), *src=av_frame_alloc();
    dst->format=src->format=AV_SAMPLE_FMT_FLTP;
    dst->nb_samples=src->nb_samples=8;
    av_channel_layout_default(&dst->ch_layout,12); av_channel_layout_default(&src->ch_layout,2);
    assert(av_frame_get_buffer(dst,0)==0 && av_frame_get_buffer(src,0)==0);
    assert(av_frame_replace(dst,src)==0 && !dst->extended_buf);
    printf("empty extended table count %d\n",dst->nb_extended_buf);
    /* Normalize the pinned stock count before teardown. */
    dst->nb_extended_buf=0;
    av_frame_free(&src); av_frame_free(&dst);
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "replace-extended")) {
        replace_extended();
        return 0;
    }
    bad_layout_owner(); callbacks();
    crops(); borrowed(); errors_and_properties();
    const int channels[]={1,2,8,9,12}, aligns[]={0,1,3,32,64};
    for (int i=0;i<5;i++) for (int a=0;a<5;a++) {
        audio(channels[i], AV_SAMPLE_FMT_S16, aligns[a]);
        audio(channels[i], AV_SAMPLE_FMT_FLTP, aligns[a]);
    }
    return ferror(stdout);
}
