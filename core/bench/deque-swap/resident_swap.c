#include "../owned-vector/owner_trace.h"
#include "vive_core.h"

struct resident { uint64_t id; vv_owner box; };
static unsigned snapshots,wrapped,distinct,same,refused;
static const void *backing,*used,*payload[trace_capacity];
static size_t first_head,first_cap,first_len,first_attempts;
static unsigned char occupied[trace_capacity];
static uint64_t first_ids[trace_capacity];

#ifndef PRISTINE
static void snapshot(const vv_slots *q,size_t head,size_t left,size_t right,bool after,bool success) {
    assert(q->cap<=trace_capacity && q->len<=q->cap && snapshots==(unsigned)after);
    if (!after) {
        backing=q->data;used=q->used;first_head=head;first_cap=q->cap;first_len=q->len;
        first_attempts=attempts;
        if (q->cap) {
            struct block b=live[index_of(q->data)];
            assert(!b.client && b.attempt==0 && b.bytes==q->cap*(sizeof(struct resident)+1));
            memcpy(occupied,q->used,q->cap);
        }
        wrapped+=(head+q->len>q->cap);
    } else {
        assert(backing==q->data && used==q->used && first_head==head && first_cap==q->cap &&
               first_len==q->len && first_attempts==attempts);
        if (q->cap) assert(memcmp(occupied,q->used,q->cap)==0);
        assert(success==(left<q->len && right<q->len));
        if (!success) ++refused;
        else if (left==right) ++same;
        else ++distinct;
    }
    for (size_t i=0;i<q->len;++i) {
        size_t pos=(head+i)&(q->cap-1);
        assert(q->used[pos]);
        struct resident item;
        memcpy(&item,(const unsigned char*)q->data+pos*sizeof item,sizeof item);
        assert(item.id<q->len && item.box.len==2 && item.box.data[0]==(item.id&3) && item.box.data[1]==((item.id&3)^90));
        assert(live[index_of(item.box.data)].attempt==item.id+1);
        if (!after) { first_ids[i]=item.id;payload[item.id]=item.box.data; }
        else {
            size_t from=success && i==left?right:success && i==right?left:i;
            assert(item.id==first_ids[from] && item.box.data==payload[item.id]);
        }
    }
    ++snapshots;
}
#endif
#include "unit.c"

int main(void) {
    uint64_t cap,n,front,left,right;
    int denied;
    while (scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %d",
                 &cap,&n,&front,&left,&right,&denied)==6) {
        trace_begin(denied);
        snapshots=0;
        uint64_t h=0;
        bool ok=vive_swap(cap,n,front,left,right,&h);
#ifndef PRISTINE
        assert(snapshots==(ok?2u:0u));
#endif
        trace_print(ok,h);
    }
#ifndef PRISTINE
    fprintf(stderr,"%u %u %u %u\n",wrapped,distinct,same,refused);
#endif
}
