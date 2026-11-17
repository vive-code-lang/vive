/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_thread_queue.h"
static ThreadQueue *fftq(uint64_t word) { return (ThreadQueue *)(uintptr_t)word; }
bool fftq_alloc(uint64_t *word) { *word=(uintptr_t)av_mallocz(sizeof(ThreadQueue)); return true; }
bool fftq_cond(uint64_t q, uint64_t *status) { *status = pthread_cond_init(&fftq(q)->cond,NULL); return true; }
bool fftq_mutex(uint64_t q, uint64_t *status) { *status = pthread_mutex_init(&fftq(q)->lock,NULL); return true; }
bool fftq_streams_alloc(uint64_t q, uint64_t n, uint64_t kind, uint64_t *ready)
{
    ThreadQueue *t=fftq(q);
    t->finished=av_calloc(n,sizeof(*t->finished));
    t->nb_streams=n;
    t->type=kind;
    *ready=!!t->finished;
    return true;
}
bool fftq_values_alloc(uint64_t q, uint64_t kind, uint64_t *ready)
{
    ThreadQueue *t=fftq(q);
    t->fifo = kind == THREAD_QUEUE_FRAMES ? av_container_fifo_alloc_avframe(0) : av_container_fifo_alloc_avpacket(0);
    *ready=!!t->fifo; return true;
}
bool fftq_indices_alloc(uint64_t q, uint64_t n, uint64_t *ready)
{
    ThreadQueue *t=fftq(q);
    t->fifo_stream_index=av_fifo_alloc2(n,sizeof(unsigned),0);
    *ready=!!t->fifo_stream_index; return true;
}
bool fftq_values_free(uint64_t q) { av_container_fifo_free(&fftq(q)->fifo); return true; }
bool fftq_indices_free(uint64_t q) { av_fifo_freep2(&fftq(q)->fifo_stream_index); return true; }
bool fftq_streams_free(uint64_t q) { av_freep(&fftq(q)->finished); return true; }
bool fftq_cond_free(uint64_t q) { pthread_cond_destroy(&fftq(q)->cond); return true; }
bool fftq_mutex_free(uint64_t q) { pthread_mutex_destroy(&fftq(q)->lock); return true; }
bool fftq_free(uint64_t q) { av_free(fftq(q)); return true; }
bool fftq_lock(uint64_t q) { pthread_mutex_lock(&fftq(q)->lock); return true; }
bool fftq_unlock(uint64_t q) { pthread_mutex_unlock(&fftq(q)->lock); return true; }
bool fftq_wait(uint64_t q) { ThreadQueue *t=fftq(q); pthread_cond_wait(&t->cond,&t->lock); return true; }
bool fftq_wake(uint64_t q) { pthread_cond_broadcast(&fftq(q)->cond); return true; }
bool fftq_count(uint64_t q, uint64_t *n) { *n=fftq(q)->nb_streams; return true; }
bool fftq_flags(uint64_t q, uint64_t i, uint64_t *flags) { *flags=fftq(q)->finished[i]; return true; }
bool fftq_mark(uint64_t q, uint64_t i, uint64_t flags) { fftq(q)->finished[i]|=(int)flags; return true; }
bool fftq_choked(uint64_t q, uint64_t *value) { *value=(int64_t)fftq(q)->choked; return true; }
bool fftq_choke(uint64_t q, uint64_t value) { fftq(q)->choked=(int)value; return true; }
bool fftq_writable(uint64_t q, uint64_t *n) { *n=av_fifo_can_write(fftq(q)->fifo_stream_index); return true; }
bool fftq_readable(uint64_t q, uint64_t *n) { *n=av_container_fifo_can_read(fftq(q)->fifo); return true; }
bool fftq_index_write(uint64_t q, uint64_t i, uint64_t *status)
{
    unsigned index=i;
    *status=(int64_t)av_fifo_write(fftq(q)->fifo_stream_index,&index,1); return true;
}
bool fftq_value_write(uint64_t q, uint64_t data, uint64_t *result)
{
    *result=(int64_t)av_container_fifo_write(fftq(q)->fifo,(void *)(uintptr_t)data,0); return true;
}
bool fftq_value_read(uint64_t q, uint64_t data, uint64_t *result)
{
    *result=(int64_t)av_container_fifo_read(fftq(q)->fifo,(void *)(uintptr_t)data,0); return true;
}
bool fftq_index_read(uint64_t q, uint64_t *i)
{
    unsigned index; int ret=av_fifo_read(fftq(q)->fifo_stream_index,&index,1);
    av_assert0(ret>=0); *i=index; return true;
}
bool fftq_discard(uint64_t q, uint64_t data)
{
    void *v=(void *)(uintptr_t)data;
    if (fftq(q)->type==THREAD_QUEUE_FRAMES) av_frame_unref(v); else av_packet_unref(v);
    return true;
}
