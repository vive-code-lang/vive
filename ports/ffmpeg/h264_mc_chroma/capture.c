/* Test-only consumer. The original H.264 call site labels each reference,
 * then this wrapper records a completed checked call with the same context. */
#include "h264_mc_chroma.h"
#include <stdio.h>
#include <stdlib.h>

ViveH264MCChroma vive_trace_h264_mc_chroma;
ViveH264MCChromaShared vive_trace_h264_mc_chroma_shared;
static _Thread_local struct {
    uint8_t context[8];
    int32_t current_poc, reference_poc;
    int ready;
} ref;

void vive_mc_reference(int list,int ref_index,int field,int reference,int same,int emu,
                       int component,int long_ref,int current_poc,int reference_poc)
{
    if (ref.ready) abort();
    uint8_t context[]={list,ref_index,field,reference,same,emu,component,long_ref};
    for (unsigned i=0;i<sizeof(context);i++) ref.context[i]=context[i];
    ref.current_poc=current_poc;
    ref.reference_poc=reference_poc;
    ref.ready=1;
}

static void trace(int depth,int width,int height,int x,int y,int avg,int shared,int64_t stride)
{
    static FILE *file;
    if (!ref.ready) abort();
    ref.ready=0;
    if (!file) file=fopen(getenv("VIVE_H264_MC_TRACE"),"wb");
    uint8_t first[]={depth,width,height,x,y,avg,shared,stride<0};
    if (!file || fwrite(first,sizeof(first),1,file)!=1 ||
        fwrite(ref.context,sizeof(ref.context),1,file)!=1 ||
        fwrite(&ref.current_poc,4,1,file)!=1 || fwrite(&ref.reference_poc,4,1,file)!=1 ||
        fwrite(&stride,8,1,file)!=1) abort();
}

bool vive_h264_mc_chroma(const uint8_t *src,size_t sn,uint8_t *dst,size_t dn,uint64_t so,uint64_t to,
                         uint64_t stride,uint64_t depth,uint64_t width,uint64_t height,
                         uint64_t x,uint64_t y,uint64_t avg,uint64_t big,uint64_t *out)
{
    if (!vive_trace_h264_mc_chroma(src,sn,dst,dn,so,to,stride,depth,width,height,x,y,avg,big,out) ||
        *out != width*height) abort();
    trace(depth,width,height,x,y,avg,0,(int64_t)stride);
    return true;
}

bool vive_h264_mc_chroma_shared(uint8_t *plane,size_t n,uint64_t so,uint64_t to,uint64_t stride,
                                uint64_t depth,uint64_t width,uint64_t height,uint64_t x,uint64_t y,
                                uint64_t avg,uint64_t big,uint64_t *out)
{
    if (!vive_trace_h264_mc_chroma_shared(plane,n,so,to,stride,depth,width,height,x,y,avg,big,out) ||
        *out != width*height) abort();
    trace(depth,width,height,x,y,avg,1,(int64_t)stride);
    return true;
}
