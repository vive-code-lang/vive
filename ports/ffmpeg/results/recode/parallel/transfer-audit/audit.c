/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavutil/frame.h>
#include <libavutil/mem.h>
#include <libavutil/pixfmt.h>
#include "parallel.h"

#ifdef NDEBUG
#error "This lifetime audit requires runtime assertions"
#endif

bool vp_dec_ready(uint64_t, uint64_t, uint64_t);
bool vp_enc_source(uint64_t, uint64_t *, uint64_t *);
bool vp_enc_start(uint64_t);
bool vp_offer(uint64_t, uint64_t, uint64_t *);
bool vp_take(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vp_dec_done(uint64_t, uint64_t);
bool vp_enc_done(uint64_t, uint64_t);

enum Scenario { natural, cancel_full, source_error, cancel_setup, empty_source,
                cancel_three_live, join_error };
static const char *const names[] = {
    "natural", "cancel-full", "source-error", "cancel-setup", "empty",
    "cancel-three-live", "join-error"
};
static enum Scenario scenario;
static const uint64_t sentinel = UINT64_MAX;
static struct {
    uint64_t handle;
    unsigned freed;
} shells[3];
static struct Picture {
    uint64_t handle;
    uint8_t *pixels[3];
    AVBufferRef *refs[3];
    AVBuffer *buffers[3];
    unsigned freed[3];
} pictures[9];
static unsigned nshells, planned, received, refused;
static int terminal;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static bool third_waiting, join_called, worker_used_job, join_reported;

/* Observe the existing diagnostic event inside the launcher's mutex. Once
   offer 2 reaches its wait, the test can cancel with all three frames live. */
int audit_trace(FILE *stream, const char *format, ...)
{
    (void)stream;
    if (scenario != cancel_three_live || strncmp(format, "VIVE_PARALLEL queue ", 20))
        return 0;
    va_list args;
    va_start(args, format);
    const char *event = va_arg(args, const char *);
    uint64_t seq = va_arg(args, uint64_t);
    va_end(args);
    if (!strcmp(event, "full") && seq == 2) {
        pthread_mutex_lock(&lock);
        third_waiting = true;
        pthread_cond_broadcast(&changed);
        pthread_mutex_unlock(&lock);
    }
    return 0;
}

/* Only the join-error case substitutes an unsuccessful pthread_join. The
   still-live child accesses its job after this return, before it acknowledges. */
int audit_join(pthread_t worker, void **result)
{
    if (scenario != join_error) return pthread_join(worker, result);
    pthread_mutex_lock(&lock);
    join_called = true;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    return EINVAL;
}

void vp_capture_command(struct VPCommand *job) { (void)job; }
void vp_bind_decoder_command(const struct VPCommand *job) { (void)job; }
void vp_unbind_decoder_command(void) {}

bool ve_recode_error(const char *op, int rc)
{
    assert(scenario == join_error && !strcmp(op, "join decoder worker") && rc < 0);
    pthread_mutex_lock(&lock);
    assert(worker_used_job);
    join_reported = true;
    pthread_mutex_unlock(&lock);
    return false;
}

bool ve_frame_new(uint64_t *out)
{
    AVFrame *f = av_frame_alloc();
    assert(f);
    *out = (uintptr_t)f;
    pthread_mutex_lock(&lock);
    assert(nshells < 3);
    shells[nshells++].handle = *out;
    pthread_mutex_unlock(&lock);
    return true;
}

bool ve_frame_unref(uint64_t handle)
{
    av_frame_unref((AVFrame *)(uintptr_t)handle);
    return true;
}

bool ve_frame_free(uint64_t handle)
{
    AVFrame *f = (AVFrame *)(uintptr_t)handle;
    pthread_mutex_lock(&lock);
    unsigned i = 0;
    while (i < nshells && shells[i].handle != handle) i++;
    assert(i < nshells && shells[i].freed == 0);
    ++shells[i].freed;
    pthread_mutex_unlock(&lock);
    av_frame_free(&f);
    return true;
}

static void release_plane(void *context, uint8_t *data)
{
    unsigned *count = context;
    assert(*count == 0);
    ++*count;
    av_free(data);
}

static void fill(uint64_t handle, unsigned index)
{
    AVFrame *f = (AVFrame *)(uintptr_t)handle;
    struct Picture *p = &pictures[index];
    assert(!f->buf[0] && !f->opaque && !f->data[0]);
    p->handle = handle;
    f->opaque = p;
    f->format = AV_PIX_FMT_YUV420P;
    f->width = 27;
    f->height = 17;
    f->pts = 1000 + index;
    f->best_effort_timestamp = 2000 + index;
    for (unsigned plane = 0; plane < 3; plane++) {
        f->linesize[plane] = plane ? 14 : 27;
        size_t bytes = (size_t)f->linesize[plane] * (plane ? 9 : 17);
        uint8_t *data = av_malloc(bytes);
        assert(data);
        memset(data, (int)(13 * index + plane), bytes);
        f->buf[plane] = av_buffer_create(data, bytes, release_plane, &p->freed[plane], 0);
        assert(f->buf[plane]);
        f->data[plane] = p->pixels[plane] = data;
        p->refs[plane] = f->buf[plane];
        p->buffers[plane] = f->buf[plane]->buffer;
    }
}

static void check_picture(uint64_t handle, unsigned index)
{
    AVFrame *f = (AVFrame *)(uintptr_t)handle;
    struct Picture *p = &pictures[index];
    assert(p->handle == handle && f->opaque == p);
    assert(f->pts == (int64_t)(1000 + index) && f->best_effort_timestamp == (int64_t)(2000 + index));
    for (unsigned i = 0; i < 3; i++) {
        assert(p->refs[i] == f->buf[i] && p->buffers[i] == f->buf[i]->buffer);
        assert(p->pixels[i] == f->data[i] && f->data[i][0] == 13 * index + i);
        assert(!p->freed[i]);
    }
}

bool vive_parallel_decode(uint64_t job, uint64_t limit, uint64_t *offered)
{
    (void)limit;
    uint64_t picture = sentinel, reason = sentinel;
    assert(!vp_take(job, 0, &picture, &reason) && picture == sentinel && reason == 3);
    if (!vp_dec_ready(job, 101, 2)) return false;
    uint64_t shell;
    assert(ve_frame_new(&shell));
    for (unsigned i = 0; i < planned; i++) {
        fill(shell, i);
        uint64_t spare = sentinel;
        if (!vp_offer(job, shell, &spare)) {
            assert(spare == sentinel);
            check_picture(shell, i);
            ++refused;
            ve_frame_unref(shell);
            ve_frame_free(shell);
            vp_dec_done(job, 0);
            return false;
        }
        assert(spare && spare != shell && !((AVFrame *)(uintptr_t)spare)->buf[0]);
        shell = spare;
    }
    ve_frame_free(shell);
    assert(vp_dec_done(job, scenario != source_error));
    if (scenario == source_error) return false;
    if (scenario == join_error) {
        pthread_mutex_lock(&lock);
        while (!join_called) pthread_cond_wait(&changed, &lock);
        int fd = vp_cancel_fd();
        assert(fd >= 0 && fcntl(fd, F_GETFD) >= 0);
        worker_used_job = true;
        pthread_mutex_unlock(&lock);
    }
    *offered = planned;
    return true;
}

bool vive_parallel_encode(uint64_t job, uint64_t *frames, uint64_t *packets)
{
    uint64_t input = sentinel, stream = sentinel, spare = sentinel;
    assert(!vp_enc_source(8, &input, &stream) && input == sentinel && stream == sentinel);
    assert(!vp_offer(job, 0, &spare) && spare == sentinel);
    assert(vp_enc_source(job, &input, &stream) && input == 101 && stream == 2);
    if (scenario == cancel_setup) {
        assert(vp_enc_done(job, 0));
        return false;
    }
    uint64_t shell;
    assert(ve_frame_new(&shell) && vp_enc_start(job));
    for (;;) {
        uint64_t picture = sentinel, reason = sentinel;
        if (!vp_take(job, shell, &picture, &reason)) {
            assert(picture == sentinel && !((AVFrame *)(uintptr_t)shell)->buf[0]);
            terminal = (int)reason;
            break;
        }
        assert(reason == sentinel && picture != shell);
        check_picture(picture, received++);
        if (scenario == cancel_three_live) {
            pthread_mutex_lock(&lock);
            while (!third_waiting) pthread_cond_wait(&changed, &lock);
            pthread_mutex_unlock(&lock);
            check_picture(picture, 0);
            assert(vp_enc_done(job, 0));
            check_picture(picture, 0);
            ve_frame_unref(picture);
            ve_frame_free(picture);
            return false;
        }
        ve_frame_unref(picture);
        shell = picture;
    }
    ve_frame_free(shell);
    assert(vp_enc_done(job, terminal == 0));
    if (terminal != 0) return false;
    *frames = received;
    *packets = received;
    return true;
}

static void run(enum Scenario trial)
{
    scenario = trial;
    planned = trial == empty_source ? 0 : trial == source_error ? 3 : 9;
    nshells = received = refused = 0;
    terminal = -1;
    third_waiting = join_called = worker_used_job = join_reported = false;
    memset(shells, 0, sizeof shells);
    memset(pictures, 0, sizeof pictures);
    unsetenv("VIVE_PARALLEL_CANCEL_FULL");
    unsetenv("VIVE_PARALLEL_HOLD_CONSUMER");
    unsetenv("VIVE_PARALLEL_TRACE");
    setenv(trial == cancel_full ? "VIVE_PARALLEL_CANCEL_FULL" : "VIVE_PARALLEL_HOLD_CONSUMER", "1", 1);
    if (trial == cancel_three_live) setenv("VIVE_PARALLEL_TRACE", "1", 1);
    uint64_t frames = sentinel, packets = sentinel;
    bool ok = vp_job(9, &frames, &packets);
    bool expected = trial == natural || trial == empty_source;
    assert(ok == expected && frames == (expected ? planned : sentinel) && packets == frames);
    assert(nshells == (trial == cancel_setup ? 1 : 3));
    for (unsigned i = 0; i < nshells; i++) assert(shells[i].freed == 1);
    unsigned created = 0;
    for (unsigned i = 0; i < planned; i++) {
        if (!pictures[i].handle) continue;
        ++created;
        for (unsigned k = 0; k < 3; k++) assert(pictures[i].freed[k] == 1);
    }
    switch (trial) {
    case natural:
    case empty_source:
        assert(created == planned && received == planned && !refused && terminal == 0);
        break;
    case cancel_full:
        assert(created == 2 && !received && refused == 1 && terminal == 3);
        break;
    case source_error:
        assert(created == 3 && received == 3 && !refused && terminal == 2);
        break;
    case cancel_setup:
        assert(!created && !received && !refused && terminal == -1);
        break;
    case cancel_three_live:
        assert(created == 3 && received == 1 && refused == 1 && third_waiting && terminal == -1);
        break;
    case join_error:
        assert(created == 9 && received == 9 && !refused && terminal == 0);
        assert(join_called && worker_used_job && join_reported);
        break;
    }
    printf("{\"scenario\":\"%s\",\"status\":\"%s\",\"released_shells\":%u,"
           "\"released_planes\":%u,\"created_pictures\":%u,\"received\":%u,"
           "\"retained_on_refusal\":%u,\"terminal_reason\":%d,\"outputs_published\":%s}\n",
           names[trial], ok ? "ok" : "error", nshells, created * 3, created, received,
           refused, terminal, ok ? "true" : "false");
}

int main(void)
{
    for (enum Scenario s = natural; s <= join_error; s++) run(s);
    return 0;
}
