/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/buffer.h"
#include "libavutil/mem.h"

#define CHECK(x) do { if(!(x)) { fprintf(stderr,"pool line %d: %s\n",__LINE__,#x);exit(1); } } while (0)

void *__real_av_mallocz(size_t n);
int __real_pthread_mutex_init(pthread_mutex_t *m,const pthread_mutexattr_t *a);
static _Thread_local int fail_mallocz, fail_mutex;
void *__wrap_av_mallocz(size_t n)
{
    if(fail_mallocz){fail_mallocz=0;return NULL;}return __real_av_mallocz(n);
}
int __wrap_pthread_mutex_init(pthread_mutex_t *m,const pthread_mutexattr_t *a)
{
    if(fail_mutex){fail_mutex=0;return EAGAIN;}return __real_pthread_mutex_init(m,a);
}

enum { LIMIT=20, WIDTH=17, SLOTS=12 };
typedef struct State State;
typedef struct Item { State *owner; uint8_t *base; unsigned id,freed; } Item;
struct State {
    AVBufferPool *pool;
    Item item[LIMIT];
    unsigned allocated,destroyed,events[LIMIT+1],logged;
    unsigned offset,readonly,fail_callback_once,fail_entry_once,closed_for_data;
};
static unsigned refuse_rows,compared,model_ops,models;

static uint8_t initial(unsigned id,unsigned i) { return (uint8_t)(13+id*19+i*7); }
static void match(const uint8_t *p,const uint8_t *expected,size_t n)
{
    CHECK(!memcmp(p,expected,n));compared+=(unsigned)n;
}
static void data_free(void *opaque,uint8_t *p)
{
    Item *item=opaque;
    State *s=item->owner;
    CHECK(!item->freed++ && item->base==p);
    if(s->closed_for_data)CHECK(!s->pool);
    s->events[s->logged++]=item->id;
    av_free(p);
}
static AVBufferRef *make_data(void *opaque,size_t n)
{
    State *s=opaque;
    CHECK(s->allocated+1<LIMIT);
    if(s->fail_callback_once){s->fail_callback_once=0;return NULL;}
    Item *item=&s->item[s->allocated];
    item->owner=s;item->id=++s->allocated;
    item->base=av_malloc(n+s->offset);
    CHECK(item->base);
    for(size_t j=0;j<n+s->offset;j++)item->base[j]=initial(item->id,j);
    AVBufferRef *r=av_buffer_create(item->base,n+s->offset,data_free,item,s->readonly?AV_BUFFER_FLAG_READONLY:0);
    CHECK(r);r->data+=s->offset;r->size=n;
    if (s->fail_entry_once) { s->fail_entry_once=0;fail_mallocz=1; }
    return r;
}
static void pool_done(void *opaque)
{
    State *s=opaque;
    CHECK(!s->pool && !s->destroyed++ && s->logged==s->allocated);
    s->events[s->logged++]=0;
}
static void open_pool(State *s,size_t width)
{
    s->pool=av_buffer_pool_init2(width,s,make_data,pool_done);
    CHECK(s->pool);
}

static void mixed_held_and_cached(void)
{
    State s={0};open_pool(&s,8);
    AVBufferRef *a=av_buffer_pool_get(s.pool), *b=av_buffer_pool_get(s.pool);
    CHECK(a && b && a->data!=b->data && s.allocated==2);
    CHECK((void *)&s!=(void *)&s.item[0] && (void *)&s!=(void *)&s.item[1]);
    CHECK(av_buffer_pool_buffer_get_opaque(a)==&s.item[0] && av_buffer_pool_buffer_get_opaque(b)==&s.item[1]);
    AVBufferRef *alias=av_buffer_ref(a);
    CHECK(alias && alias->buffer==a->buffer);
    alias->data+=2;alias->size=3;
    b->data[4]=229;
    uint8_t *base=b->data;
    av_buffer_unref(&b);
    b=av_buffer_pool_get(s.pool);
    CHECK(b && b->data==base && b->data[4]==229 && s.allocated==2);
    CHECK(av_buffer_pool_buffer_get_opaque(b)==&s.item[1]);
    av_buffer_unref(&b);
    s.closed_for_data=1;
    av_buffer_pool_uninit(&s.pool);
    CHECK(!s.pool && !s.destroyed && s.logged==1 && s.events[0]==2);
    av_buffer_unref(&a);
    CHECK(av_buffer_is_writable(alias) && av_buffer_get_ref_count(alias)==1);
    CHECK(av_buffer_pool_buffer_get_opaque(alias)==&s.item[0]);
    uint8_t want[3]={initial(1,2),initial(1,3),initial(1,4)};
    match(alias->data,want,3);
    av_buffer_unref(&alias);
    CHECK(s.logged==3 && s.events[0]==2 && s.events[1]==1 && s.events[2]==0);
    puts("mixed=2_allocs cache=B opaque=A,B after_close=B final=B,A,pool");
}

static void unusual_views(void)
{
    State s={.offset=2,.readonly=1};open_pool(&s,8);
    AVBufferRef *first=av_buffer_pool_get(s.pool);
    CHECK(first && first->data==s.item[0].base+2 && first->size==8 && !av_buffer_is_writable(first));
    av_buffer_unref(&first);
    AVBufferRef *again=av_buffer_pool_get(s.pool);
    CHECK(again && again->data==s.item[0].base && again->size==8 && av_buffer_is_writable(again));
    CHECK(av_buffer_pool_buffer_get_opaque(again)==&s.item[0]);
    uint8_t expected[8];for(unsigned i=0;i<8;i++)expected[i]=initial(1,i);
    match(again->data,expected,8);
    av_buffer_pool_uninit(&s.pool);av_buffer_unref(&again);
    CHECK(s.logged==2 && s.events[0]==1 && s.events[1]==0);
}

static void failures(void)
{
    State s={0};
    fail_mallocz=1;CHECK(!av_buffer_pool_init2(17,&s,make_data,pool_done) && !fail_mallocz);refuse_rows++;
    fail_mutex=1;CHECK(!av_buffer_pool_init2(17,&s,make_data,pool_done) && !fail_mutex);refuse_rows++;
    CHECK(!s.logged);
    for(unsigned retry=0;retry<2;retry++) {
        State x={0};open_pool(&x,17);
        x.fail_callback_once=1;CHECK(!av_buffer_pool_get(x.pool) && !x.logged);refuse_rows++;
        x.fail_entry_once=1;CHECK(!av_buffer_pool_get(x.pool) && !fail_mallocz);
        CHECK(x.logged==1 && x.events[0]==1);refuse_rows++;
        AVBufferRef *r=av_buffer_pool_get(x.pool);CHECK(r && x.allocated==2);
        uint8_t *base=r->data;r->data[3]=179;
        av_buffer_unref(&r);
        fail_mallocz=1;CHECK(!av_buffer_pool_get(x.pool) && !fail_mallocz && x.logged==1);refuse_rows++;
        if(retry) {
            r=av_buffer_pool_get(x.pool);CHECK(r && r->data==base && r->data[3]==179 && x.allocated==2);
            av_buffer_unref(&r);
        }
        av_buffer_pool_uninit(&x.pool);
        CHECK(!x.pool && x.destroyed && x.logged==3 && x.events[1]==2 && x.events[2]==0);
    }
}

typedef struct ModelView { unsigned id,offset,size; } ModelView;
static unsigned random_step(unsigned *state) { *state=*state*1664525u+1013904223u;return *state; }
static void model(unsigned seed)
{
    State s={0};open_pool(&s,WIDTH);
    AVBufferRef *held[SLOTS]={0};ModelView view[SLOTS]={0};
    unsigned refs[LIMIT]={0},cache[LIMIT],cached=0,last_id=0;
    uint8_t expected[LIMIT][WIDTH];
    for(unsigned step=0;step<1024;step++) {
        unsigned x=random_step(&seed), i=(x>>12)%SLOTS, peer=(x>>19)%SLOTS;
        ModelView *m=&view[i];
        if (!m->id) {
            if (view[peer].id && (x&4)) {
                held[i]=av_buffer_ref(held[peer]);CHECK(held[i] && held[i]!=held[peer]);
                *m=view[peer];refs[m->id]++;
            } else {
                unsigned id;
                if(cached) id=cache[--cached];
                else {
                    id=++last_id;CHECK(id<LIMIT);
                    for(unsigned j=0;j<WIDTH;j++) expected[id][j]=initial(id,j);
                }
                held[i]=av_buffer_pool_get(s.pool);CHECK(held[i] && s.allocated==last_id);
                *m=(ModelView){id,0,WIDTH};refs[id]++;
            }
        } else if((x&3)==0 || !m->size) {
            av_buffer_unref(&held[i]);CHECK(!held[i]);
            if (!--refs[m->id])cache[cached++]=m->id;
            *m=(ModelView){0};
        } else if((x&3)==1) {
            unsigned skip=(x>>23)%(m->size+1);
            held[i]->data+=skip;held[i]->size-=skip;m->offset+=skip;m->size-=skip;
        } else if(refs[m->id]==1) {
            unsigned j=x%m->size;expected[m->id][m->offset+j]^=(uint8_t)x;
            held[i]->data[j]^=(uint8_t)x;
        }
        for(unsigned j=0;j<SLOTS;j++) if(view[j].id) {
            ModelView v=view[j];AVBufferRef *r=held[j];Item *item=&s.item[v.id-1];
            CHECK(av_buffer_pool_buffer_get_opaque(r)==item && r->data==item->base+v.offset && r->size==v.size);
            CHECK(av_buffer_get_ref_count(r)==refs[v.id] && av_buffer_is_writable(r)==(refs[v.id]==1));
            match(r->data,expected[v.id]+v.offset,v.size);
        }
        CHECK(!s.logged);model_ops++;
    }
    unsigned log[LIMIT+1],used=0,late[LIMIT],late_n=0;
    while(cached)log[used++]=cache[--cached];
    av_buffer_pool_uninit(&s.pool);
    CHECK(s.logged==used+(used==last_id) && !s.pool);
    for(unsigned j=0;j<SLOTS;j++) if(view[j].id) {
        unsigned id=view[j].id;
        CHECK(av_buffer_pool_buffer_get_opaque(held[j])==&s.item[id-1]);
        av_buffer_unref(&held[j]);if (!--refs[id])late[late_n++]=id;
        if(used+late_n<last_id)CHECK(s.logged==used && !s.destroyed);
    }
    while(late_n)log[used++]=late[--late_n];
    log[used++]=0;
    CHECK(s.destroyed==1 && s.logged==used && !memcmp(log,s.events,used*sizeof(*log)));
    models++;
}

typedef struct Nested {
    AVBufferPool *inner,*outer;
    uint8_t *base;
    void *inner_entry;
    char events[4];
    unsigned logged,inner_alloc,outer_alloc;
} Nested;
static void n_event(Nested *n,char c) { CHECK(n->logged<3);n->events[n->logged++]=c; }
static void nested_data(void *opaque,uint8_t *ptr)
{
    Nested *n=opaque;CHECK(ptr==n->base);n_event(n,'D');av_free(ptr);
}
static void nested_inner_done(void *opaque) { Nested *n=opaque;CHECK(!n->inner);n_event(n,'I'); }
static void nested_outer_done(void *opaque) { Nested *n=opaque;CHECK(!n->outer);n_event(n,'O'); }
static AVBufferRef *nested_inner(void *opaque,size_t size)
{
    Nested *n=opaque;CHECK(!n->inner_alloc++);n->base=av_malloc(size);CHECK(n->base);
    memset(n->base,47,size);return av_buffer_create(n->base,size,nested_data,n,0);
}
static AVBufferRef *nested_outer(void *opaque,size_t size)
{
    Nested *n=opaque;CHECK(!n->outer_alloc++);
    AVBufferRef *ref=av_buffer_pool_get(n->inner);CHECK(ref && ref->size==size);
    n->inner_entry=av_buffer_get_opaque(ref);
    CHECK(n->inner_entry!=n && av_buffer_pool_buffer_get_opaque(ref)==n);
    return ref;
}
static void nested_order(unsigned order)
{
    Nested n={0};n.inner=av_buffer_pool_init2(23,&n,nested_inner,nested_inner_done);
    n.outer=av_buffer_pool_init2(23,&n,nested_outer,nested_outer_done);CHECK(n.inner && n.outer);
    AVBufferRef *a=av_buffer_pool_get(n.outer);CHECK(a && a->data==n.base);
    CHECK(av_buffer_pool_buffer_get_opaque(a)==n.inner_entry);av_buffer_unref(&a);
    a=av_buffer_pool_get(n.outer);CHECK(a && a->data==n.base && av_buffer_pool_buffer_get_opaque(a)==n.inner_entry);
    AVBufferRef *peer=av_buffer_ref(a);CHECK(peer);peer->data+=3;peer->size=7;
    av_buffer_unref(&a);CHECK(!n.logged && av_buffer_is_writable(peer));
    if (order==0) {
        av_buffer_pool_uninit(&n.inner);av_buffer_pool_uninit(&n.outer);
        CHECK(!n.logged && av_buffer_pool_buffer_get_opaque(peer)==n.inner_entry);av_buffer_unref(&peer);
    } else if (order==1) {
        av_buffer_pool_uninit(&n.outer);av_buffer_pool_uninit(&n.inner);CHECK(!n.logged);av_buffer_unref(&peer);
    } else if (order==2) {
        av_buffer_pool_uninit(&n.outer);CHECK(!n.logged);av_buffer_unref(&peer);
        CHECK(!strcmp(n.events,"O"));av_buffer_pool_uninit(&n.inner);
    } else {
        av_buffer_unref(&peer);av_buffer_pool_uninit(&n.inner);
        CHECK(!n.logged);av_buffer_pool_uninit(&n.outer);
    }
    CHECK(!n.inner && !n.outer && n.inner_alloc==1 && n.outer_alloc==1);
    CHECK(!strcmp(n.events,order==2?"ODI":"DIO"));
    printf("nested%u=%s\n",order,n.events);
}

static _Thread_local unsigned simple_calls;
static AVBufferRef *simple_alloc(size_t size) { simple_calls++;return av_buffer_allocz(size); }
static void basic(void)
{
    av_buffer_pool_uninit(NULL);
    AVBufferPool *none=NULL;av_buffer_pool_uninit(&none);
    const unsigned sizes[]={0,1,8,65,1024};
    for(unsigned j=0;j<sizeof(sizes)/sizeof(*sizes);j++) {
        size_t n=sizes[j];
        for(unsigned kind=0;kind<3;kind++) {
            AVBufferPool *p=kind==0?av_buffer_pool_init(n,NULL):kind==1?av_buffer_pool_init(n,simple_alloc):av_buffer_pool_init2(n,NULL,NULL,NULL);
            CHECK(p);AVBufferRef *a=av_buffer_pool_get(p), *b=av_buffer_pool_get(p);
            CHECK(a&&b&&a->size==n&&b->size==n);
            CHECK(!av_buffer_pool_buffer_get_opaque(a) && !av_buffer_pool_buffer_get_opaque(b));
            uint8_t *base=a->data;av_buffer_unref(&a);a=av_buffer_pool_get(p);
            CHECK(a && a->data==base);av_buffer_pool_uninit(&p);av_buffer_unref(&a);av_buffer_unref(&b);
        }
    }
    CHECK(simple_calls==2*sizeof(sizes)/sizeof(*sizes));
}

typedef struct Reopen { AVBufferPool **slot;unsigned calls; } Reopen;
static void publish_new_pool(void *opaque)
{
    Reopen *r=opaque;
    CHECK(!*r->slot && !r->calls++);
    *r->slot=av_buffer_pool_init(23,NULL);CHECK(*r->slot);
}
static void reopen(void)
{
    for(unsigned late=0;late<2;late++) {
        AVBufferPool *pool=NULL;Reopen owner={&pool,0};
        pool=av_buffer_pool_init2(17,&owner,NULL,publish_new_pool);CHECK(pool);
        AVBufferRef *old=av_buffer_pool_get(pool);CHECK(old && old->size==17);
        if(!late)av_buffer_unref(&old);
        av_buffer_pool_uninit(&pool);
        if(late){CHECK(!owner.calls && !pool);av_buffer_unref(&old);}
        CHECK(owner.calls==1 && pool);
        AVBufferRef *fresh=av_buffer_pool_get(pool);CHECK(fresh && fresh->size==23);
        av_buffer_pool_uninit(&pool);av_buffer_unref(&fresh);
    }
}

typedef struct OwnerAlias { State state; AVBufferRef *keep; } OwnerAlias;
static AVBufferRef *create_with_peer(void *opaque,size_t n)
{
    OwnerAlias *a=opaque;
    AVBufferRef *r=make_data(&a->state,n);
    a->keep=av_buffer_ref(r);CHECK(a->keep);
    return r;
}
static void alias_pool_done(void *opaque)
{
    OwnerAlias *a=opaque;
    pool_done(&a->state);
}
static void allocator_peer(void)
{
    OwnerAlias a={0};State *s=&a.state;
    s->pool=av_buffer_pool_init2(8,&a,create_with_peer,alias_pool_done);CHECK(s->pool);
    AVBufferRef *r=av_buffer_pool_get(s->pool);
    CHECK(r && a.keep && r->buffer==a.keep->buffer && av_buffer_get_ref_count(r)==2);
    CHECK(av_buffer_pool_buffer_get_opaque(r)==&s->item[0]);
    av_buffer_pool_uninit(&s->pool);av_buffer_unref(&r);
    CHECK(!s->logged && !s->destroyed && av_buffer_is_writable(a.keep));
    av_buffer_unref(&a.keep);
    CHECK(s->logged==2 && s->events[0]==1 && s->events[1]==0);
}

enum { THREADS=4, THREAD_ROUNDS=128 };
typedef struct Parallel Parallel;
typedef struct ThreadItem { Parallel *test;uint8_t *base;unsigned id;atomic_uint destroyed; } ThreadItem;
struct Parallel {
    AVBufferPool *pool;
    pthread_barrier_t acquired,closed;
    ThreadItem item[LIMIT];
    atomic_uint allocs,frees,ended,live;
};
typedef struct Worker { Parallel *test;unsigned id;int cpu; } Worker;
static void concurrent_data(void *opaque,uint8_t *base)
{
    ThreadItem *item=opaque;CHECK(item->base==base && !atomic_exchange(&item->destroyed,1));
    atomic_fetch_add(&item->test->frees,1);av_free(base);
}
static AVBufferRef *concurrent_alloc(void *opaque,size_t size)
{
    Parallel *t=opaque;unsigned id=atomic_fetch_add(&t->allocs,1);CHECK(id<LIMIT && size==32);
    ThreadItem *item=&t->item[id];item->test=t;item->id=id;
    item->base=av_mallocz(size);CHECK(item->base);
    return av_buffer_create(item->base,size,concurrent_data,item,0);
}
static void concurrent_done(void *opaque)
{
    Parallel *t=opaque;
    CHECK(!t->pool && !atomic_exchange(&t->ended,1));
    CHECK(atomic_load(&t->frees)==atomic_load(&t->allocs));
}
static void *worker(void *opaque)
{
    Worker *w=opaque;Parallel *t=w->test;
    if(w->cpu>=0) {
        cpu_set_t mask;CPU_ZERO(&mask);CPU_SET(w->cpu,&mask);
        CHECK(!pthread_setaffinity_np(pthread_self(),sizeof(mask),&mask) && sched_getcpu()==w->cpu);
    }
    for(unsigned r=0;r<=THREAD_ROUNDS;r++) {
        AVBufferRef *buf=av_buffer_pool_get(t->pool);CHECK(buf && av_buffer_is_writable(buf));
        ThreadItem *item=av_buffer_pool_buffer_get_opaque(buf);CHECK(item->test==t && !atomic_load(&item->destroyed));
        unsigned bit=1u<<item->id;
        CHECK(!(atomic_fetch_or(&t->live,bit)&bit));
        uint8_t marker=(uint8_t)(17*w->id+3*r);
        buf->data[0]=marker;
        AVBufferRef *peer=av_buffer_ref(buf);CHECK(peer && av_buffer_get_ref_count(buf)==2);
        av_buffer_unref(&buf);CHECK(av_buffer_is_writable(peer));
        if(r==THREAD_ROUNDS) {
            pthread_barrier_wait(&t->acquired);pthread_barrier_wait(&t->closed);
            CHECK(av_buffer_pool_buffer_get_opaque(peer)==item && !t->pool);
        }
        CHECK(peer->data[0]==marker);
        atomic_fetch_and(&t->live,~bit);
        av_buffer_unref(&peer);
    }
    return NULL;
}
static void concurrent(void)
{
    int cpus[2]={-1,-1};const char *mask=getenv("VIVE_POOL_TEST_CPUS");
    if(mask)CHECK(sscanf(mask,"%d,%d",&cpus[0],&cpus[1])==2);
    for(unsigned k=0;k<8;k++) {
        Parallel t={0};pthread_t th[THREADS];Worker work[THREADS];
        t.pool=av_buffer_pool_init2(32,&t,concurrent_alloc,concurrent_done);CHECK(t.pool);
        CHECK(!pthread_barrier_init(&t.acquired,NULL,THREADS+1) && !pthread_barrier_init(&t.closed,NULL,THREADS+1));
        for(unsigned i=0;i<THREADS;i++){
            work[i]=(Worker){&t,i,cpus[i%2]};CHECK(!pthread_create(&th[i],NULL,worker,&work[i]));
        }
        pthread_barrier_wait(&t.acquired);
        CHECK(__builtin_popcount(atomic_load(&t.live))==THREADS);
        av_buffer_pool_uninit(&t.pool);CHECK(!t.pool && !atomic_load(&t.ended));
        pthread_barrier_wait(&t.closed);
        for(unsigned i=0;i<THREADS;i++)CHECK(!pthread_join(th[i],NULL));
        CHECK(!atomic_load(&t.live) && atomic_load(&t.ended)==1 && atomic_load(&t.allocs)==THREADS);
        pthread_barrier_destroy(&t.acquired);pthread_barrier_destroy(&t.closed);
    }
}

int main(void)
{
    basic();mixed_held_and_cached();unusual_views();failures();
    for(unsigned i=0;i<8;i++)model(17+i*1021);
    for(unsigned i=0;i<4;i++)nested_order(i);
    reopen();allocator_peer();concurrent();
    printf("models=%u operations=%u compared_bytes=%u refusal_rows=%u closing_pools=8 threaded_gets=%u concurrent_held_at_each_close=%u reopened_slots=2\n",
           models,model_ops,compared,refuse_rows,8*THREADS*(THREAD_ROUNDS+1),THREADS);
    return 0;
}
