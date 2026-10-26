#define _POSIX_C_SOURCE 200809L
#include "pull.h"
#include <unistd.h>

/* Darwin stdio uses __read_nocancel internally. On a pipe use the POSIX
 * read cancellation point explicitly, so joining the reader never waits for
 * an upstream writer to close. Seekable FILEs retain their stdio positions. */
ssize_t play_read(FILE *file,void *buf,size_t size,bool streaming) {
    if(!streaming) {
        size_t n=fread(buf,1,size,file);
        return ferror(file)?-1:(ssize_t)n;
    }
    size_t total=0;
    while(total<size) {
        ssize_t n=read(fileno(file),(uint8_t*)buf+total,size-total);
        if(n<0) return -1;
        if(!n) break;
        total+=(size_t)n;
    }
    return (ssize_t)total;
}

static void *read_pipe(void *opaque) {
    struct PlayPull *p=opaque;
    pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL);
    for(;;) {
        pthread_mutex_lock(&p->mutex);
        while(!p->stop && (p->ready || p->borrowed)) pthread_cond_wait(&p->change,&p->mutex);
        bool stop=p->stop;
        pthread_mutex_unlock(&p->mutex);
        if(stop) return NULL;
        /* Only the source I/O is cancellable. No handoff mutex is held at
         * fread/read, and every packet allocation belongs to the source. */
        struct PlayPacket next={0};
        pthread_setcancelstate(PTHREAD_CANCEL_ENABLE,NULL);
        bool ok=p->read(p->source,&next);
        pthread_setcancelstate(PTHREAD_CANCEL_DISABLE,NULL);
        pthread_mutex_lock(&p->mutex);
        p->packet=next; p->ok=ok; p->ready=true;
        pthread_mutex_unlock(&p->mutex);
        if(!ok || !next.bytes) return NULL;
    }
}

bool play_pull_start(struct PlayPull *p,PlayRead read,void *source,bool threaded) {
    *p=(struct PlayPull){.read=read,.source=source};
    if(!threaded) return true;
    if(pthread_mutex_init(&p->mutex,NULL)) return false;
    if(pthread_cond_init(&p->change,NULL)) { pthread_mutex_destroy(&p->mutex);return false; }
    if(pthread_create(&p->thread,NULL,read_pipe,p)) {
        pthread_cond_destroy(&p->change);pthread_mutex_destroy(&p->mutex);return false;
    }
    p->threaded=true;
    return true;
}

enum PlayPoll play_pull_next(struct PlayPull *p,struct PlayPacket *out) {
    if(!p->threaded) return p->read(p->source,out)?PLAY_READY:PLAY_ERROR;
    pthread_mutex_lock(&p->mutex);
    if(p->borrowed) { p->borrowed=false; pthread_cond_signal(&p->change); }
    enum PlayPoll state=PLAY_PENDING;
    if(p->ready) {
        *out=p->packet;
        state=p->ok?PLAY_READY:PLAY_ERROR;
        p->ready=false;p->borrowed=true;
    }
    pthread_mutex_unlock(&p->mutex);
    return state;
}

void play_pull_stop(struct PlayPull *p) {
    if(!p->threaded) return;
    pthread_mutex_lock(&p->mutex);
    p->stop=true;pthread_cond_signal(&p->change);
    pthread_mutex_unlock(&p->mutex);
    pthread_cancel(p->thread);pthread_join(p->thread,NULL);
    pthread_cond_destroy(&p->change);pthread_mutex_destroy(&p->mutex);
}
