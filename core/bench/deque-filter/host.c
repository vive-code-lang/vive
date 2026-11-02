#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

#ifndef PRISTINE
struct resident { uint64_t id; vv_owner payload; };
struct seen { uint64_t id, tag; unsigned allocation; };
static struct seen original[trace_capacity], survivors[trace_capacity];
static uint64_t visited[trace_capacity];
static const void *backing, *occupancy;
static size_t head_before, cap_before, len_before, visits, kept;
static unsigned openings, closings;
static struct seen read_cell(const void *cell) {
#ifdef WORD
    uint64_t v;
    memcpy(&v,cell,sizeof v);
    return (struct seen){v>>3,v&7,0};
#else
    struct resident item;
    memcpy(&item,cell,sizeof item);
    assert(item.payload.len==2 && item.payload.data[1]==(item.payload.data[0]^90));
    struct block b=live[index_of(item.payload.data)];
    assert(b.client && b.bytes==16);
    return (struct seen){item.id,item.payload.data[0],b.attempt};
#endif
}
#ifdef WORD
static const size_t element_size=sizeof(uint64_t);
#else
static const size_t element_size=sizeof(struct resident);
#endif
static const void *cell_at(const vv_slots *q,size_t head,size_t i) {
    size_t pos=(head+i)&(q->cap-1);
    assert(q->used[pos]);
    return (const unsigned char*)q->data+pos*element_size;
}
static void start_filter(const vv_slots *q,size_t head) {
    assert(!openings++ && q->len<=q->cap && q->cap<=trace_capacity);
    backing=q->data;occupancy=q->used;head_before=head;cap_before=q->cap;len_before=q->len;
    for(size_t i=0;i<q->len;++i) original[i]=read_cell(cell_at(q,head,i));
}
static void probe(const void *cell) {
    assert(visits<len_before);
    size_t pos=(head_before+visits)&(cap_before-1);
    assert(cell==(const unsigned char*)backing+pos*element_size);
    struct seen current=read_cell(cell), before=original[visits];
    assert(current.id==before.id && current.tag==before.tag && current.allocation==before.allocation);
    visited[visits++]=current.id;
}
static void finish_filter(const vv_slots *q,size_t head) {
    assert(!closings++ && q->data==backing && q->used==occupancy && q->cap==cap_before && head==head_before);
    size_t occupied=0,cursor=0;
    for(size_t pos=0;pos<q->cap;++pos) occupied+=q->used[pos]!=0;
    assert(q->len==occupied && q->len<=len_before);
    for(size_t i=0;i<q->len;++i) {
        struct seen live_item=read_cell(cell_at(q,head,i));
        while(cursor<len_before && original[cursor].id!=live_item.id) ++cursor;
        assert(cursor<len_before);
        survivors[kept++]=(struct seen){live_item.id,live_item.tag,live_item.allocation!=original[cursor++].allocation};
    }
}
#endif
#include "unit.c"

int main(void) {
    uint64_t cap,n,front,limit,predicate,mode,result;
    int denied;
    while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                &cap,&n,&front,&limit,&predicate,&mode,&denied)==7) {
        trace_begin(denied);
#ifndef PRISTINE
        openings=closings=visits=kept=0;
#endif
        result=0;
        bool ok=vive_retained(cap,n,front,limit,predicate,mode,&result);
        trace_print(ok,result);
#ifndef PRISTINE
        assert(openings==(unsigned)ok && closings==openings);
        printf("%u %zu %zu %zu|",openings,head_before,cap_before,len_before);
        for(size_t i=0;i<visits;++i) printf(" %"PRIu64,visited[i]);
        printf("|");
        for(size_t i=0;i<kept;++i) printf(" %"PRIu64",%u,%"PRIu64,survivors[i].id,survivors[i].allocation,survivors[i].tag);
        putchar('\n');
#endif
    }
}
