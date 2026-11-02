/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/error.h"
#include "libavutil/fifo.h"
#include "libavutil/mem.h"

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"%s:%d: %s\n",__FILE__,__LINE__,#x); exit(1); } } while(0)
enum { MAX_CAP=256, MAX_WIDTH=32 };
static unsigned seed=1408161;
static unsigned draw(void) { seed=seed*1664525u+1013904223u; return seed>>12; }
static uint8_t datum(unsigned salt,size_t i) { return (uint8_t)(salt+i*73+i/5); }
struct Model {
    AVFifo *f;
    size_t width, cap, head, used, limit;
    int automatic;
    uint8_t bytes[MAX_CAP*MAX_WIDTH];
};
struct Stats { uint64_t ops, callbacks, partial_errors, zero_stops, wrapped_grows, wrapped_states, bytes_checked; };
static void state(struct Model *m,struct Stats *s)
{
    uint8_t buf[MAX_CAP*MAX_WIDTH];
    CHECK(av_fifo_elem_size(m->f)==m->width);
    CHECK(av_fifo_can_read(m->f)==m->used && av_fifo_can_write(m->f)==m->cap-m->used);
    CHECK(!av_fifo_peek(m->f,buf,m->used,0) && !memcmp(buf,m->bytes,m->used*m->width));
    s->bytes_checked+=m->used*m->width;
}
static void consume(struct Model *m,size_t n)
{
    if(m->cap) m->head=(m->head+n)%m->cap;
    m->used-=n;
    memmove(m->bytes,m->bytes+n*m->width,m->used*m->width);
}
static int reserve(struct Model *m,size_t n)
{
    size_t room=m->cap-m->used;
    if(n<=room) return 0;
    size_t need=n-room, grow=m->limit>m->cap?m->limit-m->cap:0;
    if(!m->automatic || need>grow) return AVERROR(ENOSPC);
    m->cap+=need<grow/2?2*need:grow;
    CHECK(m->cap<=MAX_CAP);
    return 0;
}
static void direct(struct Model *m,struct Stats *s,int op,size_t n,size_t skip)
{
    uint8_t buf[24*MAX_WIDTH];unsigned salt=draw();CHECK(n<=24);
    for(size_t i=0;i<n*m->width;i++) buf[i]=datum(salt,i);
    if(op==0) {
        int expected=reserve(m,n),result=av_fifo_write(m->f,buf,n);CHECK(result==expected);
        if(!result) {memcpy(m->bytes+m->used*m->width,buf,n*m->width);m->used+=n;}
    } else {
        int invalid=skip>m->used || n>m->used-skip;
        int result=op==1?av_fifo_read(m->f,buf,n):av_fifo_peek(m->f,buf,n,skip);
        CHECK(result==(invalid?AVERROR(EINVAL):0));
        if(!result) {
            CHECK(!memcmp(buf,m->bytes+skip*m->width,n*m->width));s->bytes_checked+=n*m->width;
            if(op==1) consume(m,n);
        }
    }
}
struct Call {
    struct Model *m; struct Stats *s;
    size_t n, skip, done, calls, step, stop, first_pos;
    int writing, status, mutate;
    uint8_t *first; unsigned salt;
};
static int callback(void *opaque,void *pointer,size_t *count)
{
    struct Call *c=opaque;struct Model *m=c->m;uint8_t *buf=pointer;
    size_t pos=(m->head+(c->writing?m->used:c->skip)+c->done)%m->cap;
    size_t offer=c->n-c->done;if(offer>m->cap-pos) offer=m->cap-pos;
    CHECK(*count==offer && offer);
    CHECK(av_fifo_can_read(m->f)==m->used && av_fifo_can_write(m->f)==m->cap-m->used);
    if(!c->first) {c->first=buf;c->first_pos=pos;}
    CHECK(buf-c->first==((ptrdiff_t)pos-(ptrdiff_t)c->first_pos)*(ptrdiff_t)m->width);
    c->s->callbacks++;
    if(++c->calls==c->stop) {
        if(c->status<0) {if(c->done) c->s->partial_errors++;*count=offer;}
        else {*count=0;c->s->zero_stops++;}
        return c->status;
    }
    if(*count>c->step) *count=c->step;
    size_t size=*count*m->width;
    if(c->writing) {
        uint8_t *dst=m->bytes+(m->used+c->done)*m->width;
        for(size_t i=0;i<size;i++) dst[i]=buf[i]=datum(c->salt,c->done*m->width+i);
    } else {
        uint8_t *expected=m->bytes+(c->skip+c->done)*m->width;
        CHECK(!memcmp(buf,expected,size));c->s->bytes_checked+=size;
        if(c->mutate) for(size_t i=0;i<size;i++) expected[i]=buf[i]^=0x41;
    }
    c->done+=*count;return 0;
}
static void invoke(struct Model *m,struct Stats *s,int op,size_t n,size_t skip,size_t step,size_t stop,int status,int mutate)
{
    struct Call c={.m=m,.s=s,.n=n,.skip=skip,.step=step,.stop=stop,.writing=op==3,.status=status,.mutate=mutate,.salt=draw()};
    size_t reported=n;int expected=0,result;
    if(op==3) {
        expected=reserve(m,n);
        result=av_fifo_write_from_cb(m->f,callback,&c,&reported);
    } else {
        if(skip>m->used || n>m->used-skip) expected=AVERROR(EINVAL);
        result=op==4?av_fifo_read_to_cb(m->f,callback,&c,&reported):av_fifo_peek_to_cb(m->f,callback,&c,&reported,skip);
    }
    if(expected) CHECK(result==expected && !c.calls && reported==(op==3?n:0));
    else {
        CHECK(result==(c.calls && c.calls==stop?status:0) && reported==c.done);
        if(op==3) m->used+=reported;
        if(op==4) consume(m,reported);
    }
}
static void history(size_t width,size_t cap,int automatic,struct Stats *s)
{
    struct Model m={.width=width,.cap=cap,.automatic=automatic,.limit=50};
    m.f=av_fifo_alloc2(cap,width,automatic?AV_FIFO_FLAG_AUTO_GROW:0);CHECK(m.f);
    av_fifo_auto_grow_limit(m.f,m.limit);
    for(int i=0;i<350;i++) {
        unsigned op=draw()%10;size_t n=draw()%18,skip=op==2||op==5?draw()%(m.used+3):0;
        if(op<3) direct(&m,s,op,n,skip);
        else if(op<6) {
            size_t step=1+draw()%5,stop=draw()%7;int status=draw()%2?-71:0;
            invoke(&m,s,op,n,skip,step,stop,status,op==5 && i%3==0);
        } else if(op==6) {
            size_t d=draw()%(m.used+1);av_fifo_drain2(m.f,d);consume(&m,d);
        } else if(op==7) {
            av_fifo_reset2(m.f);m.used=m.head=0;
        } else if(op==8) {
            size_t inc=draw()%8;
            if(m.cap<100) {
                if(m.used && m.head+m.used>=m.cap) s->wrapped_grows++;
                CHECK(!av_fifo_grow2(m.f,inc));m.cap+=inc;
            }
        } else {m.limit=draw()%120;av_fifo_auto_grow_limit(m.f,m.limit);}
        if(m.used && m.head+m.used>m.cap) s->wrapped_states++;
        s->ops++;state(&m,s);
    }
    av_fifo_freep2(&m.f);CHECK(!m.f);av_fifo_freep2(&m.f);
}
static int accept_zero(void *opaque,void *buf,size_t *count)
{
    (void)opaque;(void)buf;*count=0;return 0;
}
static void growth_defaults(void)
{
    const size_t widths[]={1,3,1048577};
    for(size_t i=0;i<3;i++) {
        size_t width=widths[i],limit=1048576/width;
        if(!limit) limit=1;
        AVFifo *f=av_fifo_alloc2(0,width,AV_FIFO_FLAG_AUTO_GROW|2);CHECK(f);
        size_t n=limit+1;
        CHECK(av_fifo_write_from_cb(f,accept_zero,NULL,&n)==AVERROR(ENOSPC) && n==limit+1);
        n=limit;CHECK(!av_fifo_write_from_cb(f,accept_zero,NULL,&n) && !n);
        CHECK(!av_fifo_can_read(f) && av_fifo_can_write(f)==limit);
        av_fifo_auto_grow_limit(f,0);n=limit+1;
        CHECK(av_fifo_write_from_cb(f,accept_zero,NULL,&n)==AVERROR(ENOSPC) && n==limit+1);
        av_fifo_freep2(&f);
    }
}
static void edges(struct Stats *s)
{
    struct Model m={.width=3,.cap=5,.limit=5};
    m.f=av_fifo_alloc2(5,3,0);CHECK(m.f);
    direct(&m,s,0,5,0);av_fifo_drain2(m.f,4);consume(&m,4);
    direct(&m,s,0,4,0);state(&m,s);
    invoke(&m,s,5,5,0,1,2,-71,1);state(&m,s);
    invoke(&m,s,4,5,0,1,2,-71,0);state(&m,s);
    invoke(&m,s,4,4,0,1,0,0,0);state(&m,s);
    invoke(&m,s,3,5,0,1,2,-71,0);state(&m,s);
    invoke(&m,s,5,1,0,1,1,7,0);state(&m,s);
    size_t count=7;
    CHECK(av_fifo_write_from_cb(m.f,callback,NULL,&count)==AVERROR(ENOSPC) && count==7);
    count=SIZE_MAX;CHECK(av_fifo_peek_to_cb(m.f,callback,NULL,&count,0)==AVERROR(EINVAL) && count==0);
    CHECK(av_fifo_grow2(m.f,SIZE_MAX)==AVERROR(EINVAL));
    av_max_alloc(20);CHECK(av_fifo_grow2(m.f,20)==AVERROR(ENOMEM));state(&m,s);
    av_max_alloc(INT_MAX);av_fifo_freep2(&m.f);
    CHECK(!av_fifo_alloc2(4,0,0));CHECK(!av_fifo_alloc2(SIZE_MAX,2,0));
    m=(struct Model){.width=1,.cap=1,.limit=12,.automatic=1};
    m.f=av_fifo_alloc2(1,1,AV_FIFO_FLAG_AUTO_GROW);CHECK(m.f);av_fifo_auto_grow_limit(m.f,m.limit);
    invoke(&m,s,3,5,0,1,1,-71,0);CHECK(m.cap==9 && !m.used);state(&m,s);
    av_fifo_freep2(&m.f);
}
int main(void)
{
    struct Stats s={0};const size_t widths[]={1,3,4,8,13,24,32}, caps[]={0,1,3,5,8,17};
    growth_defaults();edges(&s);
    for(size_t a=0;a<sizeof(widths)/sizeof(*widths);a++)
        for(size_t b=0;b<sizeof(caps)/sizeof(*caps);b++)
            for(int grow=0;grow<2;grow++) history(widths[a],caps[b],grow,&s);
    printf("{\"operations\":%"PRIu64",\"callbacks\":%"PRIu64",\"later_errors\":%"PRIu64",\"zero_stops\":%"PRIu64
           ",\"wrapped_grows\":%"PRIu64",\"wrapped_states\":%"PRIu64",\"bytes_checked\":%"PRIu64"}\n",
           s.ops,s.callbacks,s.partial_errors,s.zero_stops,s.wrapped_grows,s.wrapped_states,s.bytes_checked);
}
