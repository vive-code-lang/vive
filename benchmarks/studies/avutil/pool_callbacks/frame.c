/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the original libavfilter frame pool with several simultaneously
 * live frames. Its video pools and extended audio planes consume AVBufferPool. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavfilter/framepool.h"
#include "libavutil/mem.h"
#include "libavutil/pixfmt.h"
#include "libavutil/samplefmt.h"

#define CHECK(x) do { if(!(x)){fprintf(stderr,"frame pool line %d: %s\n",__LINE__,#x);exit(1);} } while(0)
static unsigned video_calls,allocated,released,refuse_at,refused;
typedef struct Data { uint8_t *ptr;unsigned frees; } Data;
static Data data[16];
static void release(void *opaque,uint8_t *p)
{
    Data *d=opaque;CHECK(d->ptr==p && !d->frees++);released++;av_free(p);
}
static AVBufferRef *allocate(size_t n)
{
    if (++video_calls==refuse_at) {refused++;return NULL;}
    CHECK(allocated<16);Data *d=&data[allocated++];d->ptr=av_mallocz(n);CHECK(d->ptr);
    return av_buffer_create(d->ptr,n,release,d,0);
}
static AVBufferRef *plane(AVFrame *f,unsigned i)
{
    return i<AV_NUM_DATA_POINTERS ? f->buf[i] : f->extended_buf[i-AV_NUM_DATA_POINTERS];
}
static void history(unsigned kind)
{
    unsigned count=kind==0?3:kind==1?1:10;
    FFFramePool *pool=kind==0?ff_frame_pool_video_init(allocate,65,33,AV_PIX_FMT_YUV420P,32):
                      ff_frame_pool_audio_init(NULL,kind==1?2:10,71,kind==1?AV_SAMPLE_FMT_S16:AV_SAMPLE_FMT_S32P,32);
    CHECK(pool);
    if(kind==0) {
        refuse_at=3;CHECK(!ff_frame_pool_get(pool) && refused==1 && allocated==2 && !released);
    }
    AVFrame *one=ff_frame_pool_get(pool);CHECK(one);
    CHECK((kind==0 && one->width==65 && one->height==33) || (kind!=0 && one->nb_samples==71));
    AVFrame *kept=av_frame_clone(one);CHECK(kept && !av_frame_is_writable(kept));
    AVFrame *two=ff_frame_pool_get(pool);CHECK(two);
    uint8_t *base[10];
    for(unsigned i=0;i<count;i++) {
        CHECK(plane(one,i)!=NULL && plane(two,i)!=NULL && plane(one,i)->buffer!=plane(two,i)->buffer);
        memset(one->extended_data[i],(int)(31+i),8);
        memset(two->extended_data[i],(int)(91+i),8);
        base[i]=plane(two,i)->data;
        CHECK(!((uintptr_t)two->extended_data[i]%32));
        if(kind==0) CHECK(av_buffer_pool_buffer_get_opaque(plane(two,i))!=NULL);
    }
    av_frame_free(&one);av_frame_free(&two);CHECK(av_frame_is_writable(kept));
    AVFrame *again=ff_frame_pool_get(pool);CHECK(again && av_frame_is_writable(again));
    if(kind==0)CHECK(allocated==6 && !released);
    unsigned seen=0;
    printf("mode=%u planes=%u reuse=",kind,count);
    for(unsigned i=0;i<count;i++){
        unsigned j=0;while(j<count && plane(again,i)->data!=base[j])j++;
        CHECK(j<count && !(seen&(1u<<j)));seen|=1u<<j;
        for(unsigned k=0;k<8;k++)CHECK(again->extended_data[i][k]==91+j);
        printf("%s%u",i?",":"",j);
    }
    ff_frame_pool_uninit(&pool);CHECK(!pool && (kind!=0 || released==0));
    for(unsigned i=0;i<count;i++)for(unsigned j=0;j<8;j++)CHECK(kept->extended_data[i][j]==31+i);
    av_frame_free(&kept);CHECK(kind!=0 || !released);
    av_frame_free(&again);CHECK(kind!=0 || released==allocated);
    printf(" retained_bytes=%u\n",count*8);
}
int main(void)
{
    history(0);history(1);history(2);
    printf("video_allocator_calls=%u successful=%u finalizers=%u refused_planes=%u\n",video_calls,allocated,released,refused);
    return 0;
}
