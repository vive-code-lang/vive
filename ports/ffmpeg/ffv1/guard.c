/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ffv1_rice_vive.h"

static uint8_t *bits(uint64_t wire, unsigned length, unsigned lead, unsigned cut)
{
    size_t bytes = (lead + cut + 7) / 8;
    uint8_t *src = malloc(bytes ? bytes : 1);
    assert(src);
    memset(src, 0xff, bytes);
    for (unsigned i = 0; i < cut; ++i) {
        unsigned pos = lead + i;
        if (!((wire >> (length-i-1)) & 1))
            src[pos/8] &= ~(1u << (7-pos%8));
    }
    return src;
}

/* Pack a contiguous stream outside FFmpeg and read it with only its final
 * bit count. Adjacent symbols share bytes and carry one adaptive context. */
static unsigned stream(unsigned width)
{
    enum { count = 129 };
    uint8_t data[(count*31+7)/8] = {0};
    int value[count], half = 1 << (width-1);
    uint64_t encoder=(UINT64_C(1)<<56)|(width==1 ? 2 : 4), decoder=encoder, end=0, pos=0;
    for (unsigned i=0; i<count; ++i) {
        value[i] = (int)((i*i*99) & (2*half-1)) - half;
        uint64_t wire,n,next;
        assert(vive_ffv1_rice_put((uint64_t)(int64_t)value[i],width,encoder,sizeof(data)*8-end,&wire,&n,&next));
        for (unsigned bit=0; bit<n; ++bit,++end)
            data[end/8] |= ((wire >> (n-bit-1)) & 1) << (7-end%8);
        encoder=next;
    }
    for (unsigned i=0; i<count; ++i) {
        uint64_t decoded,n,next;
        assert(vive_ffv1_rice_get(data,(end+7)/8,pos,end,width,decoder,&decoded,&n,&next));
        assert(decoded==(uint64_t)(int64_t)value[i]);
        pos+=n;
        decoder=next;
    }
    assert(pos==end && encoder==decoder);
    return count;
}

int main(void)
{
    unsigned accepted=0, short_bits=0, short_bytes=0, short_sink=0, streamed=0;
    for (unsigned width=1; width<=19; ++width) {
        streamed+=stream(width);
        int bound = 1 << (width-1);
        int values[] = {0, 1, -1, 23, -25, bound-1, -bound};
        for (unsigned lead=0; lead<8; ++lead) {
            for (size_t i=0; i<sizeof(values)/sizeof(*values); ++i) {
                int v = ((uint32_t)(values[i]+bound) & (2*bound-1)) - bound;
                uint64_t state = UINT64_C(1)<<56, wire, length, next;
                assert(vive_ffv1_rice_put((uint64_t)(int64_t)v,width,state,31,&wire,&length,&next));
                uint64_t value,used,after;
                uint8_t *src = bits(wire,length,lead,length);
                assert(vive_ffv1_rice_get(src,(lead+length+7)/8,lead,lead+length,width,state,&value,&used,&after));
                assert(value==(uint64_t)(int64_t)v && used==length && after==next);
                ++accepted;
                free(src);
                for (unsigned cut=0; cut<length; ++cut) {
                    src=bits(wire,length,lead,cut);
                    value=991; used=992; after=993;
                    assert(!vive_ffv1_rice_get(src,(lead+cut+7)/8,lead,lead+cut,width,state,&value,&used,&after));
                    assert(value==991 && used==992 && after==993);
                    free(src);
                    ++short_bits;
                }
                size_t n=(lead+length+7)/8-1;
                src=malloc(n ? n : 1);
                assert(src);
                memset(src,0,n);
                assert(!vive_ffv1_rice_get(src,n,lead,lead+length,width,state,&value,&used,&after));
                assert(value==991 && used==992 && after==993);
                free(src);
                ++short_bytes;
                assert(!vive_ffv1_rice_put((uint64_t)(int64_t)v,width,state,length-1,&value,&used,&after));
                assert(value==991 && used==992 && after==993);
                ++short_sink;
            }
        }
    }
    printf("{\"accepted\":%u,\"truncated_bits\":%u,\"truncated_physical_bytes\":%u,"
           "\"short_sinks\":%u,\"contiguous_stream_symbols\":%u}\n",
           accepted,short_bits,short_bytes,short_sink,streamed);
    return 0;
}
