#include "vive_buffers.h"

static struct position { unsigned id; uint64_t tag; } after[trace_capacity];
static struct position before[trace_capacity];
static const void *base,*original_payload[trace_capacity];
static size_t original_length,original_capacity;
static unsigned snapshots;

static struct position item_at(const vv_buffer *vec,size_t i,void **allocation) {
#ifdef WORDS
    uint64_t word;
    memcpy(&word,(unsigned char*)vec->data+i*sizeof word,sizeof word);
    *allocation=NULL;
    return (struct position){0,word};
#else
    vv_owner owner;
    memcpy(&owner,(unsigned char*)vec->data+i*sizeof owner,sizeof owner);
    assert(owner.len==2 && owner.data[1]==(owner.data[0]^90));
    struct block b=live[index_of(owner.data)];
    assert(b.client && b.bytes==16);
    *allocation=owner.data;
    return (struct position){b.attempt,owner.data[0]};
#endif
}
static void audit_begin(const vv_buffer *vec) {
    assert(!snapshots++ && vec->len<=trace_capacity);
    base=vec->data;original_length=vec->len;original_capacity=vec->cap;
    for(size_t i=0;i<vec->len;++i) {
        void *allocation;
        before[i]=item_at(vec,i,&allocation);original_payload[i]=allocation;
    }
}
static void audit_end(const vv_buffer *vec) {
    assert(snapshots++==1 && base==vec->data && original_length==vec->len && original_capacity==vec->cap);
    for(size_t i=0;i<vec->len;++i) {
        void *allocation;
        after[i]=item_at(vec,i,&allocation);
        if(after[i].id==before[i].id) assert(allocation==original_payload[i]);
    }
}
