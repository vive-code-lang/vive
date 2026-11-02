#include <dlfcn.h>
static _Thread_local VideoState *front_live;
static FILE *front_log;
struct FrontHeld { AVBufferRef *buffer; int serial; uint8_t before[32]; };
static struct FrontHeld front_owner[8];
static int front_nheld;

static void front_begin(VideoState *is)
{
    if (front_time!=INT64_MIN || !getenv("S32_TRACE")) return;
    if (!front_log) {
        front_log=fopen(getenv("S32_TRACE"),"w");
        if (!front_log) abort();
        setvbuf(front_log,NULL,_IOLBF,0);
    }
    front_live=is;front_mutex=is->pictq.mutex;
}

static void front_live_clock(double pts,int serial)
{
    if (front_live && front_log)
        fprintf(front_log,"clock\t%d\t%d\t%016"PRIx64"\n",front_locked,serial,av_double2int(pts));
}

static void front_before_next(FrameQueue *f)
{
    if (!front_live || !front_log || f!=&front_live->pictq) return;
    Frame *previous=&f->queue[f->rindex];
    Frame *current=&f->queue[(f->rindex+f->rindex_shown)%f->max_size];
    int serial=previous->serial;
    fprintf(front_log,"advance\t%d\t%d\t%d\t%d\t%d\t%d\t%016"PRIx64"\t%d\t%d\n",
        front_live->videoq.serial,previous->serial,current->serial,f->rindex,f->rindex_shown,
        front_live->paused,av_double2int(current->pts),front_live->step,front_live->frame_drops_late);
    if (!previous->frame->buf[0] || previous->frame->buf[0]->size<32) return;
    for (int i=0;i<front_nheld;++i) if (front_owner[i].serial==serial) return;
    if (front_nheld==8) return;
    struct FrontHeld *h=&front_owner[front_nheld++];
    h->buffer=av_buffer_ref(previous->frame->buf[0]);
    if (!h->buffer) abort();
    h->serial=serial;
    memcpy(h->before,h->buffer->data,32);
    fprintf(front_log,"hold\t%d\t%zu\t%d\n",serial,h->buffer->size,av_buffer_get_ref_count(h->buffer));
}

static void front_after_next(FrameQueue *f)
{
    if (front_live && f==&front_live->pictq && front_log)
        fprintf(front_log,"advanced\t%d\t%d\t%d\t%d\t%d\n",
            front_live->videoq.serial,f->rindex,f->rindex_shown,front_live->force_refresh,front_live->paused);
}

static void front_after_destroy(FrameQueue *f)
{
    if (!front_live || f!=&front_live->pictq || !front_log) return;
    for (int i=0;i<front_nheld;++i) {
        struct FrontHeld *h=&front_owner[i];
        fprintf(front_log,"release\t%d\t%zu\t%d\t%d\n",h->serial,h->buffer->size,
                av_buffer_get_ref_count(h->buffer),!memcmp(h->before,h->buffer->data,32));
        av_buffer_unref(&h->buffer);
    }
    fflush(front_log);
    front_live=NULL;front_mutex=NULL;
}

static void front_note_present(void)
{
    if (!front_live || !front_log || !front_live->pictq.rindex_shown) return;
    Frame *picture=&front_live->pictq.queue[front_live->pictq.rindex];
    fprintf(front_log,"present\t%d\t%d\t%016"PRIx64"\t%d\t%d\t%d\n",front_live->videoq.serial,
        picture->serial,av_double2int(picture->pts),front_live->force_refresh,front_live->paused,front_live->step);
}

static void front_state(VideoState *is)
{
    static int known;
    static void (*report)(int,int,int);
    static int last_paused=-2,last_step=-2,last_serial=-2;
    if (front_time!=INT64_MIN || !getenv("S32_TRACE")) return;
    if (!known) {report=dlsym(RTLD_DEFAULT,"front_observed_state");known=1;}
    if (report) report(is->paused,is->step,is->videoq.serial);
    if (front_log && (is->paused!=last_paused || is->step!=last_step || is->videoq.serial!=last_serial)) {
        last_paused=is->paused;last_step=is->step;last_serial=is->videoq.serial;
        fprintf(front_log,"control\t%d\t%d\t%d\n",last_paused,last_step,last_serial);
    }
}
