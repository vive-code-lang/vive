#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

#ifndef PRISTINE
struct resident {uint64_t id;vv_owner box;};
struct old_cell {uint64_t id;size_t pos;const void *payload;};
static struct old_cell originals[trace_capacity];
static uint64_t output[trace_capacity],yields[trace_capacity];
static size_t old_head,old_capacity,old_length,survivors,yielded,moved;
static const void *old_data,*old_used;
static uint64_t left,right;
static bool active;
static unsigned openings;
static struct old_cell element(const vv_slots *q,size_t pos) {
    assert(q->used[pos]);
#ifdef WORD
    uint64_t value;
    memcpy(&value,(const unsigned char*)q->data+pos*sizeof value,sizeof value);
    return (struct old_cell){value>>3,pos,NULL};
#else
    struct resident x;
    memcpy(&x,(const unsigned char*)q->data+pos*sizeof x,sizeof x);
    assert(x.box.len==2 && x.box.data[0]==(x.id&3) && x.box.data[1]==((x.id&3)^90));
    return (struct old_cell){x.id,pos,x.box.data};
#endif
}
static void begin(const vv_slots *q,size_t head,uint64_t first,uint64_t stop) {
    assert(!active && !openings++ && q->len<=q->cap && q->cap<=trace_capacity);
    active=true;old_data=q->data;old_used=q->used;old_head=head;old_capacity=q->cap;old_length=q->len;
    left=first;right=stop;
    for(size_t i=0;i<q->len;++i) originals[i]=element(q,(head+i)&(q->cap-1));
}
static void finish(const vv_slots *q,size_t head) {
    assert(active);active=false;
    bool valid=left<=right && right<=old_length;
    size_t width=valid?(size_t)(right-left):0;
    size_t suffix=valid?old_length-right:0;
    size_t short_side=width?(left<suffix?left:suffix):0;
    size_t next_head=width && left<suffix?(old_head+width)&(old_capacity-1):old_head;
    assert(q->data==old_data && q->used==old_used && q->cap==old_capacity && head==next_head);
    assert(q->len==old_length-width && moved==short_side);
    size_t changes=0,occupied=0;
    for(size_t j=0;j<q->cap;++j)occupied+=q->used[j]!=0;
    assert(occupied==q->len);
    for(size_t i=0;i<q->len;++i) {
        size_t old=valid && i>=left?i+width:i;
        struct old_cell original=originals[old],current=element(q,(head+i)&(q->cap-1));
        assert(current.id==original.id && current.payload==original.payload);
        output[survivors++]=current.id;
        changes+=original.pos!=current.pos;
    }
    assert(changes==short_side);
}
static void record_yield(uint64_t id) {if(active)yields[yielded++]=id;}
#endif
#include "unit.c"
int main(void) {
    uint64_t cap,n,front,lo,hi,style,limit,h;int denied;
    while(scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                &cap,&n,&front,&lo,&hi,&style,&limit,&denied)==8) {
        trace_begin(denied);h=0;
#ifndef PRISTINE
        active=false;openings=0;yielded=survivors=moved=0;
#endif
        bool ok=vive_drain(cap,n,front,lo,hi,style,limit,&h);trace_print(ok,h);
#ifndef PRISTINE
        assert(!active && openings==(unsigned)ok);
        printf("%u %zu %zu %zu %zu|",openings,old_head,old_length,old_capacity,moved);
        for(size_t i=0;i<yielded;++i)printf(" %"PRIu64,yields[i]);
        putchar('|');for(size_t i=0;i<survivors;++i)printf(" %"PRIu64,output[i]);
        putchar('\n');
#endif
    }
}
