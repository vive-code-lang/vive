/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavformat/url.h"
#include "libavutil/mem.h"

int main(void)
{
    const char *patterns[]={NULL,"","file","pipe,subfile","ALL","ALL,-pipe","FILE","gopher,http,tcp","missing"};
    for (int write=0;write<=1;write++) {
        void *iter=NULL;
        const char *name,*first=NULL;
        printf("%s:",write?"write":"read");
        while((name=avio_enum_protocols(&iter,write))) {
            if (!first)first=name;
            const AVClass *c=avio_protocol_get_class(name);
            printf(" %s=%s",name,c?c->class_name:"-");
        }
        if (iter!=NULL)return 2;
        name=avio_enum_protocols(&iter,write);
        if ((first||name)&&(!first||!name||strcmp(first,name)))return 3;
        puts("");
    }
    void *iter=NULL;const AVClass *c;
    printf("classes:");
    while ((c=ff_urlcontext_child_class_iterate(&iter)))printf(" %s",c->class_name);
    void *end=iter;
    if (ff_urlcontext_child_class_iterate(&iter)!=NULL||iter!=end)return 4;
    puts("");
    if (avio_protocol_get_class("unregistered-vive-transport"))return 5;
    for (size_t i=0;i<sizeof(patterns)/sizeof(*patterns);i++) {
        for (size_t j=0;j<sizeof(patterns)/sizeof(*patterns);j++) {
            const URLProtocol **list=ffurl_get_protocols(patterns[i],patterns[j]);
            if(!list)return 6;
            printf("%zu/%zu:",i,j);
            for (size_t k=0;list[k];k++)printf(" %s",list[k]->name);
            puts("");av_free(list);
        }
    }
    return 0;
}
