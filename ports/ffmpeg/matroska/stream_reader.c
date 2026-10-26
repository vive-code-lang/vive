/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "reader_internal.h"
#include <stdlib.h>
#include <string.h>

enum { KEEP_ELEMENT=1, KEEP_SEGMENT, ENTER_CLUSTER, SKIP_BODY, READ_TIME, SIMPLE_BLOCK, BLOCK_GROUP };
enum { METADATA_LIMIT=16*1024*1024, BLOCK_LIMIT=64*1024*1024 };

struct Buffer { uint8_t *ptr; size_t size, capacity; };

static bool reserve(struct Buffer *b, size_t size, size_t limit)
{
    if (size > limit) return false;
    if (size <= b->capacity) return true;
    size_t cap=b->capacity ? b->capacity*2 : 256;
    if (cap<size) cap=size;
    if (cap>limit) cap=limit;
    uint8_t *p=realloc(b->ptr,cap);
    if (!p) return false;
    b->ptr=p; b->capacity=cap;
    return true;
}

static bool read_exact(FILE *input,uint8_t *out,size_t n)
{
    return !n || fread(out,1,n,input)==n;
}

/* 1 is a complete checked header, 0 is a genuine EOF between headers. */
static int read_head(FILE *input,uint8_t raw[12],uint64_t *width,uint64_t *tag,uint64_t *size,uint64_t *unknown)
{
    size_t n=0;
    for (;;) {
        if (!vive_mkv_head_need(raw,n,width,tag,size,unknown)) return -1;
        if (*tag) return 1;
        size_t want=(size_t)*width-n;
        size_t got=fread(raw+n,1,want,input);
        if (got!=want) return n==0 && got==0 && feof(input) && !ferror(input) ? 0 : -1;
        n+=got;
    }
}

static bool skip(FILE *input,uint64_t size)
{
    uint8_t scratch[32768];
    while (size) {
        size_t n=size>sizeof(scratch) ? sizeof(scratch) : (size_t)size;
        if (!read_exact(input,scratch,n)) return false;
        size-=n;
    }
    return true;
}

const char *vive_mkv_visit_stream(FILE *input,bool all,const struct ViveMkvBorrowVisitor *v,void *ctx)
{
    struct MkvReader r={.visitor=v,.ctx=ctx,.all=all};
    struct Buffer header={0}, body={0};
    uint64_t phase=0, pos=0, seg=0, cluster=0, stamp=0;
    const char *error=NULL;
    for (;;) {
        uint8_t raw[12];
        uint64_t width,tag,size,unknown,op,next,seg_end,bound,clock;
        int got=read_head(input,raw,&width,&tag,&size,&unknown);
        if (got<0) { error="element header"; break; }
        if (!got) {
            uint64_t complete;
            if (!vive_mkv_stream_end(phase,pos,seg,cluster,stamp,&complete)) error="truncated input";
            else if (phase==2) error=mkv_read_metadata(&r,header.ptr,header.size,true);
            break;
        }
        if (!vive_mkv_stream_plan(phase,pos,seg,cluster,stamp,tag,width,size,unknown,
                                  &op,&next,&seg_end,&bound,&clock)) { error="element bounds"; break; }
        uint64_t origin=pos+width;
        if (op==KEEP_ELEMENT || op==KEEP_SEGMENT) {
            size_t payload=op==KEEP_SEGMENT ? 0 : (size_t)size;
            if (size>METADATA_LIMIT && op==KEEP_ELEMENT) { error="metadata limit"; break; }
            size_t required=header.size+(size_t)width+payload;
            if (!reserve(&header,required,METADATA_LIMIT)) { error="metadata limit"; break; }
            memcpy(header.ptr+header.size,raw,(size_t)width);
            if (!read_exact(input,header.ptr+header.size+width,payload)) { error="metadata read"; break; }
            header.size=required;
            pos=origin+payload;
        } else if (op==ENTER_CLUSTER) {
            if (phase==2 && (error=mkv_read_metadata(&r,header.ptr,header.size,true))) break;
            pos=origin;
        } else if (op==SKIP_BODY) {
            if (!skip(input,size)) { error="metadata read"; break; }
            pos=origin+size;
        } else if (op==READ_TIME) {
            uint8_t ticks[8];
            if (!read_exact(input,ticks,(size_t)size) || !vive_mkv_stream_time(ticks,(size_t)size,&clock)) {
                error="cluster timestamp"; break;
            }
            pos=origin+size;
        } else {
            if (size>BLOCK_LIMIT || !reserve(&body,(size_t)size,BLOCK_LIMIT)) { error="block limit"; break; }
            body.size=(size_t)size;
            if (!read_exact(input,body.ptr,body.size)) { error="block read"; break; }
            uint64_t b[12], emit;
            pos=origin+size;
            b[0]=pos; b[1]=bound; b[2]=clock;
            if (!vive_mkv_block_detail(body.ptr,body.size,0,size,op==SIMPLE_BLOCK,clock,
                                b+3,b+4,b+5,b+6,b+7,b+8,b+9,b+10,b+11) ||
                !vive_mkv_pick(header.ptr,header.size,r.header[1],r.header[2],b[3],
                               r.selected[0],r.selected[1],all,clock,&emit)) { error="packet"; break; }
            if (emit && (error=mkv_deliver_block(&r,body.ptr,body.size,origin,b))) break;
        }
        phase=next; seg=seg_end; cluster=bound; stamp=clock;
    }
    free(body.ptr); free(header.ptr);
    return error;
}
