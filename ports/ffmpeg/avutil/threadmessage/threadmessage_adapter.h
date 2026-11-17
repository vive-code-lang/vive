/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vive_threadmessage.h"

struct AVThreadMessageQueue {
    AVFifo *fifo;
    AVMutex lock;
    AVCond cond[2];  /* readers, writers */
    int errors[2];
    unsigned elsize;
    void (*free_func)(void *);
};

static AVThreadMessageQueue *vmq(uint64_t q) { return (void *)(uintptr_t)q; }
bool ff_vmq_alloc(uint64_t *q) { *q = (uintptr_t)av_mallocz(sizeof(AVThreadMessageQueue)); return true; }
bool ff_vmq_release(uint64_t q) { av_free(vmq(q)); return true; }
bool ff_vmq_owned(uint64_t slot,uint64_t *q) { *q = (uintptr_t)*(AVThreadMessageQueue **)(uintptr_t)slot; return true; }
bool ff_vmq_publish(uint64_t slot,uint64_t q) { *(AVThreadMessageQueue **)(uintptr_t)slot=vmq(q); return true; }
bool ff_vmq_owner_free(uint64_t slot) { av_freep((void *)(uintptr_t)slot); return true; }
bool ff_vmq_init(uint64_t key,uint64_t part,uint64_t *error)
{
    AVThreadMessageQueue *q = vmq(key);
    int rc = part ? ff_cond_init(&q->cond[part-1],NULL) : ff_mutex_init(&q->lock,NULL);
    *error = (int64_t)AVERROR(rc); return true;
}
bool ff_vmq_destroy(uint64_t key,uint64_t part)
{
    AVThreadMessageQueue *q = vmq(key);
    if (part) ff_cond_destroy(&q->cond[part-1]); else ff_mutex_destroy(&q->lock);
    return true;
}
bool ff_vmq_ring_init(uint64_t key,uint64_t capacity,uint64_t width,uint64_t *ok)
{
    AVThreadMessageQueue *q=vmq(key);
    q->fifo=av_fifo_alloc2(capacity,width,0); q->elsize=(unsigned)width;
    *ok = q->fifo != NULL; return true;
}
bool ff_vmq_ring_free(uint64_t key) { av_fifo_freep2(&vmq(key)->fifo); return true; }
bool ff_vmq_lock(uint64_t key) { ff_mutex_lock(&vmq(key)->lock); return true; }
bool ff_vmq_unlock(uint64_t key) { ff_mutex_unlock(&vmq(key)->lock); return true; }
bool ff_vmq_wait(uint64_t key,uint64_t dir)
{
    AVThreadMessageQueue *q=vmq(key); ff_cond_wait(&q->cond[dir],&q->lock); return true;
}
bool ff_vmq_signal(uint64_t key,uint64_t dir,uint64_t all)
{
    AVCond *cond=&vmq(key)->cond[dir];
    if (all) ff_cond_broadcast(cond); else ff_cond_signal(cond);
    return true;
}
bool ff_vmq_available(uint64_t key,uint64_t dir,uint64_t *n)
{
    AVFifo *f=vmq(key)->fifo; *n=dir ? av_fifo_can_write(f) : av_fifo_can_read(f); return true;
}
bool ff_vmq_error(uint64_t key,uint64_t dir,uint64_t *err)
{
    *err=(int64_t)vmq(key)->errors[dir]; return true;
}
bool ff_vmq_set_error(uint64_t key,uint64_t dir,uint64_t err)
{
    vmq(key)->errors[dir]=(int)err; return true;
}
bool ff_vmq_io(uint64_t key,uint64_t dir,uint64_t data)
{
    AVFifo *f=vmq(key)->fifo; void *msg=(void *)(uintptr_t)data;
    if (dir) av_fifo_write(f,msg,1); else av_fifo_read(f,msg,1);
    return true;
}
bool ff_vmq_has_disposer(uint64_t key,uint64_t *yes) { *yes=vmq(key)->free_func!=NULL; return true; }
bool ff_vmq_dispose(uint64_t key,uint64_t address) { vmq(key)->free_func((void *)(uintptr_t)address); return true; }
static int vmq_free_items(void *arg,void *buf,size_t *count)
{
    AVThreadMessageQueue *q=arg;
    av_assert0(vive_avmq_dispose((uintptr_t)q,(uintptr_t)buf,*count,q->elsize)); return 0;
}
bool ff_vmq_consume(uint64_t key,uint64_t count)
{
    AVThreadMessageQueue *q=vmq(key); size_t n=count;
    av_fifo_read_to_cb(q->fifo,vmq_free_items,q,&n); return true;
}

int av_thread_message_queue_alloc(AVThreadMessageQueue **out,unsigned n,unsigned size)
{
    uint64_t result;
    av_assert0(vive_avmq_open((uintptr_t)out,n,size,HAVE_THREADS,AVERROR(EINVAL),AVERROR(ENOMEM),AVERROR(ENOSYS),&result));
    return (int)result;
}
void av_thread_message_queue_free(AVThreadMessageQueue **out)
{
    av_assert0(vive_avmq_close((uintptr_t)out,HAVE_THREADS));
}
void av_thread_message_queue_set_free_func(AVThreadMessageQueue *q,void (*callback)(void *))
{
    if (HAVE_THREADS) q->free_func=callback;
}
int av_thread_message_queue_nb_elems(AVThreadMessageQueue *q)
{
    uint64_t result;
    av_assert0(vive_avmq_count((uintptr_t)q,HAVE_THREADS,AVERROR(ENOSYS),&result));
    return (int)result;
}
static int vmq_transfer(AVThreadMessageQueue *q,void *data,unsigned flags,unsigned dir)
{
    uint64_t result;
    av_assert0(vive_avmq_transfer((uintptr_t)q,(uintptr_t)data,dir,flags,HAVE_THREADS,AVERROR(EAGAIN),AVERROR(ENOSYS),&result));
    return (int)result;
}
int av_thread_message_queue_send(AVThreadMessageQueue *q,void *msg,unsigned flags) { return vmq_transfer(q,msg,flags,1); }
int av_thread_message_queue_recv(AVThreadMessageQueue *q,void *msg,unsigned flags) { return vmq_transfer(q,msg,flags,0); }
void av_thread_message_queue_set_err_send(AVThreadMessageQueue *q,int err) { av_assert0(vive_avmq_notify((uintptr_t)q,1,(int64_t)err,HAVE_THREADS)); }
void av_thread_message_queue_set_err_recv(AVThreadMessageQueue *q,int err) { av_assert0(vive_avmq_notify((uintptr_t)q,0,(int64_t)err,HAVE_THREADS)); }
void av_thread_message_flush(AVThreadMessageQueue *q) { av_assert0(vive_avmq_flush((uintptr_t)q,HAVE_THREADS)); }
