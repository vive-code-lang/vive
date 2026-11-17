/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavutil/pixdesc.h"
#include "libavcodec/h274.h"

#ifndef H274_REFERENCE
#define H274_REFERENCE ff_reference_h274_apply
#endif
#ifndef H274_CANDIDATE
#define H274_CANDIDATE ff_h274_apply_film_grain
#endif
int H274_REFERENCE(AVFrame *, const AVFrame *, const AVFilmGrainParams *);
int H274_CANDIDATE(AVFrame *, const AVFrame *, const AVFilmGrainParams *);
int ff_reference_h274_supported(int model, enum AVPixelFormat format);

static unsigned randword(unsigned *seed)
{
    *seed = *seed * 1664525 + 1013904223;
    return *seed >> 10;
}

static AVFrame *image(int width, int height, int negative, int gap, unsigned seed)
{
    AVFrame *f = av_frame_alloc();
    if (!f)
        return NULL;
    f->format = AV_PIX_FMT_YUV420P;
    f->width = width;
    f->height = height;
    for (int c = 0; c < 3; c++) {
        int w = c ? (width+1)/2 : width, h = c ? (height+1)/2 : height;
        /* The synthesis worker processes full 8x8 data beyond visible edges
         * until its final clipped blend. Retain that backing and guard bytes. */
        int pitch = ((w+7)&~7) + gap, rows = (h+7)&~7;
        AVBufferRef *b = av_buffer_alloc(32 + rows*pitch);
        if (!b) { av_frame_free(&f); return NULL; }
        f->buf[c] = b;
        for (size_t j=0; j<b->size; j++) b->data[j] = randword(&seed);
        f->data[c] = b->data + 13 + (negative ? (rows-1)*pitch : 0);
        f->linesize[c] = negative ? -pitch : pitch;
    }
    return f;
}

static AVFilmGrainParams parameters(unsigned number, int interval)
{
    AVFilmGrainParams p = { .type=AV_FILM_GRAIN_PARAMS_H274 };
    AVFilmGrainH274Params *h = &p.codec.h274;
    const int scale[] = {127, 511, -247, 0, 32767, -32768};
    h->log2_scale_factor = number % 8;
    p.seed = number & 1 ? UINT64_MAX - number : number * 65537;
    for (int c=0;c<3;c++) {
        h->component_model_present[c] = (number >> c) & 1;
        h->num_intensity_intervals[c] = 1 + (interval < 0 ? 0 : interval);
        h->num_model_values[c] = 3;
        for (int j=0;j<h->num_intensity_intervals[c];j++) {
            int match = j == interval;
            h->intensity_interval_lower_bound[c][j] = match ? 0 : 238;
            h->intensity_interval_upper_bound[c][j] = match ? 255 : 17;
            h->comp_model_value[c][j][0] = scale[(number+c)%6];
            h->comp_model_value[c][j][1] = (int)((number+9*c) % 23) - 3;
            h->comp_model_value[c][j][2] = (int)((number*3+2*c) % 21) - 2;
        }
        /* Two valid intervals with different scale: the first matching
         * interval must win even if a later match would be stronger. */
        if (interval == 2) {
            h->intensity_interval_lower_bound[c][1] = 40;
            h->intensity_interval_upper_bound[c][1] = 166;
            h->comp_model_value[c][1][0] = -231;
        }
        if ((number & 31) == 31)
            h->comp_model_value[c][interval < 0 ? 0 : interval][1] = 20000;
    }
    return p;
}

static int same(const AVFrame *a, const AVFrame *b)
{
    for (int c=0;c<3;c++)
        if (memcmp(a->buf[c]->data, b->buf[c]->data, a->buf[c]->size)) return 0;
    return 1;
}

static int compare(unsigned n, int w, int h, int interval, int unsupported)
{
    AVFilmGrainParams p = parameters(n,interval);
    AVFrame *in[2], *out[2];
    int ret[2];
    if (unsupported == 1) p.codec.h274.model_id = 1;
    for (int i=0;i<2;i++) {
        in[i] = image(w,h,n&1,5,n);
        out[i] = image(w,h,n&2,11,n+581);
        if (!in[i] || !out[i]) return 2;
        if (unsupported==2)
            in[i]->format = out[i]->format = AV_PIX_FMT_YUV444P;
    }
    ret[0] = H274_REFERENCE(out[0],in[0],&p);
    ret[1] = H274_CANDIDATE(out[1],in[1],&p);
    int ok = ret[0] == ret[1] && (unsupported ? ret[0]<0 : ret[0]==0)
             && same(in[0],in[1]) && same(out[0],out[1]);
    if (!ok)
        fprintf(stderr,"frame %u %dx%d interval %d mode %d status %d/%d\n",
                n,w,h,interval,unsupported,ret[0],ret[1]);
    for (int i=0;i<2;i++) {av_frame_free(&out[i]);av_frame_free(&in[i]);}
    return !ok;
}

static int compare_shared(unsigned mask, int shift, int reverse, int negative)
{
    AVFilmGrainParams p = parameters(mask, 0);
    AVFrame *in[2], *out[2];
    for (int i = 0; i < 2; i++) {
        in[i] = image(37, 19, negative, 13, mask + 11);
        if (!in[i] || !(out[i] = av_frame_clone(in[i])))
            return 2;
        for (int c = 0; c < 3; c++) {
            int h = c ? (in[i]->height + 1) / 2 : in[i]->height;
            if (reverse) {
                out[i]->data[c] += (((h + 7) & ~7) - 1) * out[i]->linesize[c];
                out[i]->linesize[c] = -out[i]->linesize[c];
            }
            out[i]->data[c] += shift;
        }
    }
    int a = H274_REFERENCE(out[0], in[0], &p);
    int b = H274_CANDIDATE(out[1], in[1], &p);
    int ok = !a && !b && same(in[0], in[1]);
    if (!ok)
        fprintf(stderr, "shared mask %u shift %d reverse %d negative %d: %d/%d\n",
                mask, shift, reverse, negative, a, b);
    for (int i = 0; i < 2; i++) { av_frame_free(&out[i]); av_frame_free(&in[i]); }
    return !ok;
}

typedef struct Start {
    pthread_mutex_t lock;
    pthread_cond_t ready;
    int released;
} Start;

typedef struct Worker {
    Start *start;
    unsigned id;
    int ret;
} Worker;

static void *parallel_apply(void *opaque)
{
    Worker *w = opaque;
    pthread_mutex_lock(&w->start->lock);
    while (!w->start->released)
        pthread_cond_wait(&w->start->ready,&w->start->lock);
    pthread_mutex_unlock(&w->start->lock);
    /* Equal seeds hit the same cold pattern cache; distinct seeds request
     * other patterns. Both independent library instances race their first fill. */
    w->ret = compare(7 + 8*(w->id % 3),53,35,0,0);
    return NULL;
}

int main(void)
{
    Start start = {PTHREAD_MUTEX_INITIALIZER,PTHREAD_COND_INITIALIZER,0};
    pthread_t tids[6];
    Worker workers[6];
    for (int i=0;i<6;i++) {
        workers[i] = (Worker){&start,i,0};
        if (pthread_create(&tids[i], NULL, parallel_apply, &workers[i])) return 2;
    }
    pthread_mutex_lock(&start.lock);
    start.released = 1;
    pthread_cond_broadcast(&start.ready);
    pthread_mutex_unlock(&start.lock);
    for (int i=0;i<6;i++) {
        if (pthread_join(tids[i],NULL) || workers[i].ret) return 1;
    }
    pthread_cond_destroy(&start.ready);
    pthread_mutex_destroy(&start.lock);
    static const int shapes[][2]={{1,1},{7,7},{8,8},{9,10},{15,17},{16,16},{17,15},
                                  {31,32},{32,31},{33,33},{65,35}};
    static const int intervals[]={-1,0,2,126,127,128,255};
    int cases=6;
    for(unsigned s=0;s<sizeof(shapes)/sizeof(shapes[0]);s++)
        for(unsigned r=0;r<sizeof(intervals)/sizeof(intervals[0]);r++)
            for(unsigned sign=0;sign<4;sign++) {
                unsigned n=4*(s*7+r)+sign;
                if(compare(n,shapes[s][0],shapes[s][1],intervals[r],0))return 1;
                cases++;
            }
    for(int mode=1;mode<=2;mode++) {
        if(compare(7,23,19,0,mode))return 1;
        cases++;
    }
    for (unsigned mask = 0; mask < 8; mask++)
        for (int reverse = 0; reverse < 2; reverse++) {
            if (compare_shared(mask, 0, reverse, mask & 1))
                return 1;
            cases++;
        }
    for (int shift = -3; shift <= 3; shift += 6)
        for (int negative = 0; negative < 2; negative++)
            for (int reverse = 0; reverse < 2; reverse++) {
                if (compare_shared(7, shift, reverse, negative))
                    return 1;
                cases++;
            }
    int predicates = 0;
    const AVPixFmtDescriptor *fmt = NULL;
    while ((fmt = av_pix_fmt_desc_next(fmt))) {
        enum AVPixelFormat id = av_pix_fmt_desc_get_id(fmt);
        for (int model = -1; model <= 1; model++) {
            if (ff_h274_film_grain_params_supported(model, id) != ff_reference_h274_supported(model, id)) {
                fprintf(stderr, "model %d format %s: capability differs\n", model, fmt->name);
                return 1;
            }
            predicates++;
        }
    }
    printf("%d complete H.274 frame and backing comparisons including six concurrent cold-cache calls, "
           "%d format decisions\n", cases, predicates);
    return 0;
}
