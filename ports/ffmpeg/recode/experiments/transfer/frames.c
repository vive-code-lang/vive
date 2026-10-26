/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "audit.h"
#include <assert.h>
#include <pthread.h>
#include <string.h>
#include <libavutil/frame.h>
#include <libavutil/mem.h>
#include <libavutil/pixfmt.h>

struct Picture {
    uint64_t id;
    AVFrame *frame;
    uint8_t *planes[3];
    AVBuffer *buffers[3];
    int releases[3];
    pthread_t created_on;
};
static struct Picture pictures[2];
static pthread_mutex_t audit = PTHREAD_MUTEX_INITIALIZER;
static unsigned attempts, finished, denied, crossed;
static uint64_t retired[2];

void audit_reset(unsigned refusal)
{
    memset(pictures, 0, sizeof pictures);
    attempts = finished = crossed = 0;
    denied = refusal;
}

unsigned audit_finished(void) { return finished; }
uint64_t audit_id(unsigned i) { assert(i < finished); return retired[i]; }
unsigned audit_cross_thread(void) { return crossed; }

static void release_plane(void *context, uint8_t *data)
{
    int *count = context;
    assert(*count == 0);
    ++*count;
    av_free(data);
}

bool ht_make(uint64_t id, uint64_t *out)
{
    pthread_mutex_lock(&audit);
    unsigned i = attempts++;
    if (i + 1 == denied) {
        pthread_mutex_unlock(&audit);
        return false;
    }
    assert(i < 2);
    struct Picture *p = &pictures[i];
    p->id = id;
    p->created_on = pthread_self();
    AVFrame *f = p->frame = av_frame_alloc();
    assert(f);
    f->opaque = p;
    f->width = 17;
    f->height = 9;
    f->format = AV_PIX_FMT_YUV420P;
    for (int plane = 0; plane < 3; plane++) {
        f->linesize[plane] = plane ? 9 : 17;
        size_t n = (size_t)f->linesize[plane] * (plane ? 5 : 9);
        uint8_t *data = av_malloc(n);
        assert(data);
        memset(data, (int)(id + plane), n);
        f->buf[plane] = av_buffer_create(data, n, release_plane, &p->releases[plane], 0);
        assert(f->buf[plane]);
        f->data[plane] = p->planes[plane] = data;
        p->buffers[plane] = f->buf[plane]->buffer;
    }
    *out = (uintptr_t)f;
    pthread_mutex_unlock(&audit);
    return true;
}

bool ht_release(uint64_t handle, uint64_t *out)
{
    AVFrame *f = (AVFrame *)(uintptr_t)handle;
    pthread_mutex_lock(&audit);
    struct Picture *p = f->opaque;
    assert(p->frame == f && finished < 2);
    p->frame = NULL;
    for (int plane = 0; plane < 3; plane++) {
        assert(p->planes[plane] == f->data[plane]);
        assert(p->buffers[plane] == f->buf[plane]->buffer && !p->releases[plane]);
        assert(f->data[plane][0] == p->id + plane);
    }
    retired[finished++] = p->id;
    crossed += !pthread_equal(p->created_on, pthread_self());
    *out = 2 * p->id + 100;
    av_frame_free(&f);
    for (int plane = 0; plane < 3; plane++) assert(p->releases[plane] == 1);
    pthread_mutex_unlock(&audit);
    return true;
}
