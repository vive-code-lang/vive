/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/buffer.h"
#include "libavutil/dict.h"
#include "libavutil/error.h"
#include "libavutil/frame.h"
#include "libavutil/mem.h"
#undef NDEBUG
#include <assert.h>

typedef struct Set {
    AVFrameSideData **entries;
    int used;
} Set;

static void snapshot(const Set *s)
{
    printf("array %d",s->used);
    for (int i=0;i<s->used;i++) {
        AVFrameSideData *e=s->entries[i];
        AVDictionaryEntry *key=av_dict_get(e->metadata,"origin",NULL,0);
        printf(" [%d %zu %td %d %s]",e->type,e->size,e->data-e->buf->data,
               e->size ? *e->data : 0, key ? key->value : "-");
    }
    putchar('\n');
}

static void fill(AVFrameSideData *e,int marker)
{
    if (e->size) memset(e->data,marker,e->size);
}

static void descriptors(void)
{
    for (int i=-2;i<=AV_FRAME_DATA_EXIF+3;i++) {
        const AVSideDataDescriptor *d=av_frame_side_data_desc(i);
        const char *label=av_frame_side_data_name(i);
        assert(d==av_frame_side_data_desc(i) && ((!d && !label) || (d && d->name==label)));
        printf("%d %d %s\n",i,d ? d->props : 0,label ? label : "-");
    }
}

static void ownership(void)
{
    const enum AVFrameSideDataType types[]={AV_FRAME_DATA_A53_CC, AV_FRAME_DATA_SEI_UNREGISTERED,
                                            (enum AVFrameSideDataType)777};
    for (unsigned t=0;t<3;t++) for (unsigned flags=0;flags<8;flags++) {
        Set dest={0}, source={0};
        AVFrameSideData *old=av_frame_side_data_new(&dest.entries,&dest.used,types[t],7,0);
        fill(old,11); av_dict_set(&old->metadata,"origin","old",0);
        AVBufferRef *ref=av_buffer_alloc(16), *hold=av_buffer_ref(ref);
        memset(ref->data,43,ref->size);
        ref->data+=3; ref->size-=3;
        AVFrameSideData *added=av_frame_side_data_add(&dest.entries,&dest.used,types[t],&ref,flags);
        printf("add %d %u %d %d %d\n",types[t],flags,!!added,!!ref,av_buffer_get_ref_count(hold));
        assert(!added || ((ref!=NULL)==!!(flags & AV_FRAME_SIDE_DATA_FLAG_NEW_REF)));
        av_buffer_unref(&ref); av_buffer_unref(&hold);
        snapshot(&dest);
        AVFrameSideData *e=av_frame_side_data_new(&source.entries,&source.used,types[t],19,0);
        fill(e,71); e->data+=4; e->size-=7;
        av_dict_set(&e->metadata,"origin","source",0);
        int rc=av_frame_side_data_clone(&dest.entries,&dest.used,e,flags);
        printf("clone %d %u %d %d\n",types[t],flags,rc,av_buffer_get_ref_count(e->buf));
        snapshot(&dest);
        av_frame_side_data_free(&source.entries,&source.used);
        av_frame_side_data_free(&dest.entries,&dest.used);
        assert(!source.entries && !dest.entries && !source.used && !dest.used);
    }
}

static void flags_and_views(void)
{
    Set s={0};
    const enum AVFrameSideDataType kinds[]={AV_FRAME_DATA_MOTION_VECTORS,AV_FRAME_DATA_SEI_UNREGISTERED,
        AV_FRAME_DATA_DOVI_METADATA,AV_FRAME_DATA_AFD,AV_FRAME_DATA_SEI_UNREGISTERED,AV_FRAME_DATA_ICC_PROFILE};
    for (unsigned i=0;i<sizeof(kinds)/sizeof(*kinds);i++)
        fill(av_frame_side_data_new(&s.entries,&s.used,kinds[i],5,0),10+i);
    assert(av_frame_side_data_get(s.entries,s.used,AV_FRAME_DATA_SEI_UNREGISTERED)==s.entries[1]);
    av_frame_side_data_remove_by_props(&s.entries,&s.used,AV_SIDE_DATA_PROP_COLOR_DEPENDENT |
                                       AV_SIDE_DATA_PROP_SIZE_DEPENDENT);
    snapshot(&s);
    av_frame_side_data_remove(&s.entries,&s.used,AV_FRAME_DATA_SEI_UNREGISTERED);
    snapshot(&s);
    assert(av_frame_side_data_clone(NULL,&s.used,s.entries[0],0)==AVERROR(EINVAL));
    assert(av_frame_side_data_clone(&s.entries,NULL,s.entries[0],0)==AVERROR(EINVAL));
    assert(av_frame_side_data_clone(&s.entries,&s.used,NULL,0)==AVERROR(EINVAL));
    AVFrameSideData **empty=NULL;
    assert(av_frame_side_data_clone(&empty,&s.used,s.entries[0],0)==AVERROR(EINVAL));
    av_frame_side_data_free(&s.entries,&s.used);
}

struct Observer {Set *set; int calls;};
static void release_and_append(void *opaque,uint8_t *payload)
{
    struct Observer *o=opaque;
    printf("release %d %d %d\n",o->calls,o->set->used,*payload);
    o->calls++;
    AVFrameSideData *e=av_frame_side_data_new(&o->set->entries,&o->set->used,AV_FRAME_DATA_SEI_UNREGISTERED,2,0);
    assert(e); fill(e,60+o->calls);
    av_free(payload);
}
static void reentrant_remove(void)
{
    Set s={0};
    struct Observer observe={&s,0};
    uint8_t *data=av_malloc(4); memset(data,53,4);
    AVBufferRef *ref=av_buffer_create(data,4,release_and_append,&observe,0);
    assert(av_frame_side_data_add(&s.entries,&s.used,AV_FRAME_DATA_AFD,&ref,0));
    assert(!ref);
    fill(av_frame_side_data_new(&s.entries,&s.used,AV_FRAME_DATA_A53_CC,3,0),19);
    av_frame_side_data_remove(&s.entries,&s.used,AV_FRAME_DATA_AFD);
    assert(observe.calls==1);
    snapshot(&s);
    av_frame_side_data_free(&s.entries,&s.used);
}

static void refused_replacement(void)
{
    Set s={0};
    AVFrameSideData *only=av_frame_side_data_new(&s.entries,&s.used,AV_FRAME_DATA_AFD,8,0);
    fill(only,37); av_dict_set(&only->metadata,"origin","kept",0);
    av_max_alloc(1);
    AVFrameSideData *r=av_frame_side_data_new(&s.entries,&s.used,AV_FRAME_DATA_AFD,99,
                                              AV_FRAME_SIDE_DATA_FLAG_REPLACE);
    av_max_alloc(INT_MAX);
    assert(!r && s.used==1 && s.entries[0]==only && *only->data==37);
    snapshot(&s);
    av_max_alloc(1);
    r=av_frame_side_data_new(&s.entries,&s.used,AV_FRAME_DATA_AFD,99,
                              AV_FRAME_SIDE_DATA_FLAG_UNIQUE | AV_FRAME_SIDE_DATA_FLAG_REPLACE);
    av_max_alloc(INT_MAX);
    assert(!r && !s.used);
    av_frame_side_data_free(&s.entries,&s.used);
}

static void unique_self_clone(void)
{
    Set s={0};
    AVFrameSideData *src=av_frame_side_data_new(&s.entries,&s.used,AV_FRAME_DATA_AFD,12,0);
    fill(src,91); src->data+=3; src->size=5;
    av_dict_set(&src->metadata,"origin","retained",0);
    assert(!av_frame_side_data_clone(&s.entries,&s.used,src,AV_FRAME_SIDE_DATA_FLAG_UNIQUE));
    assert(s.used==1 && s.entries[0]->size==5 && *s.entries[0]->data==91 &&
           s.entries[0]->data==s.entries[0]->buf->data+3);
    snapshot(&s);
    AVBufferRef *held=av_buffer_ref(s.entries[0]->buf);
    av_max_alloc(1);
    int rc=av_frame_side_data_clone(&s.entries,&s.used,s.entries[0],AV_FRAME_SIDE_DATA_FLAG_UNIQUE);
    av_max_alloc(INT_MAX);
    assert(rc==AVERROR(ENOMEM) && !s.used && av_buffer_get_ref_count(held)==1);
    av_buffer_unref(&held);
    av_frame_side_data_free(&s.entries,&s.used);
}
int main(int argc,char **argv)
{
    if (argc==2 && !strcmp(argv[1],"refused-replacement")) { refused_replacement(); return 0; }
    if (argc==2 && !strcmp(argv[1],"unique-self-clone")) { unique_self_clone(); return 0; }
    descriptors(); ownership(); flags_and_views(); reentrant_remove();
    return ferror(stdout);
}
