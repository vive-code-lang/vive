/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <ctype.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_desc.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

static const char *optional(const char *s) { return s ? s : "<absent>"; }
static void name_probe(char *key)
{
    const AVCodecDescriptor *found=avcodec_descriptor_get_by_name(key);
    printf(" %d",found ? (int)found->id : -1);
}

int main(int argc,char **argv)
{
    const AVCodecDescriptor *d=NULL,*cursor;
    if (argc>1 && !strcmp(argv[1],"null-name")) return !!avcodec_descriptor_get_by_name(NULL);
    if (argc>1 && !strcmp(argv[1],"unaligned")) {
        const AVCodecDescriptor *first=avcodec_descriptor_next(NULL);
        const AVCodecDescriptor *invalid=(const AVCodecDescriptor *)((const uint8_t *)first+1);
        return !!avcodec_descriptor_next(invalid);
    }
    unsigned count=0,last=0,total_profiles=0,total_mime=0;
    while ((d=avcodec_descriptor_next(d))) {
        av_assert0(d==avcodec_descriptor_get(d->id) && d==avcodec_descriptor_get_by_name(d->name));
        av_assert0(d->type==avcodec_get_type(d->id));
        av_assert0(count==0 || (unsigned)d->id>last);
        char *key=av_malloc(strlen(d->name)+3);av_assert0(key);
        printf("codec %u %u %d %x %s %s",count,(unsigned)d->id,d->type,d->props,d->name,optional(d->long_name));
        strcpy(key,d->name);key[0]=(char)toupper((unsigned char)key[0]);name_probe(key);
        strcpy(key,d->name);key[strlen(key)-1]=0;name_probe(key);
        strcpy(key,d->name);strcat(key,"_");name_probe(key);
        key[0]=(char)0xfe;name_probe(key);
        av_free(key);putchar('\n');
        if(d->mime_types)
            for(const char *const *m=d->mime_types;*m;m++,total_mime++) printf("mime %s\n",*m);
        if(d->profiles) {
            const AVProfile *p=d->profiles;
            for(;p->profile!=AV_PROFILE_UNKNOWN;p++,total_profiles++) {
                const char *found=avcodec_profile_name(d->id,p->profile);
                av_assert0(found && !strcmp(found,p->name));printf("profile %d %s\n",p->profile,p->name);
            }
            printf("end profile %d %s\n",p->profile,optional(p->name));
        }
        count++;last=d->id;
    }
    cursor=avcodec_descriptor_next(NULL);
    for(unsigned id=0;id<last+2;id++) {
        const AVCodecDescriptor *want=NULL;
        if(cursor && cursor->id==id) {want=cursor;cursor=avcodec_descriptor_next(cursor);}
        av_assert0(avcodec_descriptor_get((enum AVCodecID)id)==want);
        av_assert0(avcodec_get_type((enum AVCodecID)id)==(want?want->type:AVMEDIA_TYPE_UNKNOWN));
    }
    const unsigned int extra[]={INT_MAX,INT_MAX+1U,UINT_MAX-1,UINT_MAX};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);i++) av_assert0(!avcodec_descriptor_get((enum AVCodecID)extra[i]));
    av_assert0(!avcodec_descriptor_get_by_name("") && !avcodec_descriptor_get_by_name("never a codec"));
    printf("records %u ids %u profiles %u mimes %u\n",count,last+2,total_profiles,total_mime);return 0;
}
