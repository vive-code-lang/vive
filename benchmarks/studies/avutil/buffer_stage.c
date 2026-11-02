/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "libavutil/buffer.h"
#include "libavutil/mem.h"
static unsigned callbacks;
static void drop(void *opaque,uint8_t *data) { (void)opaque; ++callbacks; av_free(data); }
static uint64_t now(void) { struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec; }
int main(int argc,char **argv) {
    if(argc!=3)return 1;
    unsigned count=(unsigned)strtoul(argv[2],0,10), released=0;
    uint64_t total=0,start=now();
    for(unsigned i=0;i<count;++i) {
        uint8_t *data=av_malloc(256);if(!data)return 2;
        for(unsigned j=0;j<256;j++)data[j]=(uint8_t)(i+j);
        AVBufferRef *base=av_buffer_create(data,256,drop,NULL,0);if(!base)return 3;
        AVBufferRef *refs[64]={0};
        unsigned n=!strcmp(argv[1],"mask")?6:8;
        for(unsigned j=0;j<n;++j) {
            unsigned at=(j*11+i)%64;refs[at]=av_buffer_ref(base);
            if(!refs[at] || refs[at]->data!=data)return 4;
            if(!strcmp(argv[1],"allocation")) {
                if(av_buffer_make_writable(&refs[at])<0 || refs[at]->data==data || memcmp(refs[at]->data,data,256))return 5;
            }
            if(!strcmp(argv[1],"resize")) {
                if(av_buffer_realloc(&refs[at],384)<0 || refs[at]->data==data || memcmp(refs[at]->data,data,256))return 9;
                if(av_buffer_realloc(&refs[at],320)<0 || refs[at]->size!=320 || memcmp(refs[at]->data,data,256))return 10;
            }
            if(!strcmp(argv[1],"replace")) {
                AVBufferRef *dst=NULL;
                if(av_buffer_replace(&dst,refs[at])<0 || dst->data!=data || av_buffer_make_writable(&refs[at])<0)return 11;
                if(av_buffer_replace(&dst,refs[at])<0 || dst->data!=refs[at]->data || memcmp(dst->data,data,256))return 12;
                if(av_buffer_replace(&dst,NULL)<0 || dst)return 13;
            }
            total+=refs[at]->data[(j+i)%256];
        }
        for(unsigned j=0;j<64;++j){released+=refs[j]!=NULL;av_buffer_unref(&refs[j]);if(refs[j])return 6;}
        if(!av_buffer_is_writable(base))return 7;
        av_buffer_unref(&base);
    }
    uint64_t elapsed=now()-start;
    if(callbacks!=count)return 8;
    printf("%s %u %u %u %" PRIu64 " %" PRIu64 "\n",argv[1],count,released,callbacks,total,elapsed);
    return 0;
}
