/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "probe.h"
#include <stdlib.h>
#include <string.h>
#include <strings.h>

extern bool vive_probe_mkv_metadata(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_mkv_child(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_mkv_text(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_mkv_target(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_mkv_track_info(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *);

static struct Text literal(const char *s)
{ return (struct Text){(const uint8_t *)s,strlen(s)}; }
static bool field(const struct Probe *p,uint64_t start,uint64_t end,uint64_t id,struct Text *s)
{
    uint64_t at,len;
    if (!vive_probe_mkv_text(p->bytes,p->size,start,end,id,&at,&len)) return false;
    *s=(struct Text){at ? p->bytes+at : NULL,len}; return true;
}
static bool put(struct Tags *tags,struct Text key,struct Text value)
{
    if (!key.data || !value.data) return true;
    for (size_t i=0;i<tags->count;i++) {
        struct Text old=tags->items[i].key;
        if (key.len==old.len && !strncasecmp((const char *)key.data,(const char *)old.data,key.len)) {
            tags->items[i]=(struct Tag){key,value}; return true;
        }
    }
    if (tags->count==tags->capacity) {
        size_t capacity=tags->capacity ? tags->capacity*2 : 4;
        if (capacity<tags->capacity || capacity>SIZE_MAX/sizeof(*tags->items)) return false;
        void *mem=realloc(tags->items,capacity*sizeof(*tags->items));
        if (!mem) return false;
        tags->items=mem; tags->capacity=capacity;
    }
    tags->items[tags->count++]=(struct Tag){key,value}; return true;
}
bool probe_mkv_info(struct Probe *p,uint64_t media)
{
    uint64_t a,b; struct Text title,encoder;
    return vive_probe_mkv_metadata(p->bytes,p->size,media,&a,&b,&p->tags_start,&p->tags_end) &&
        field(p,a,b,0x7ba9,&title) && put(&p->tags,literal("title"),title) &&
        field(p,a,b,0x4d80,&encoder) && put(&p->tags,literal("encoder"),encoder);
}
bool probe_mkv_track_fields(struct Probe *p,struct Stream *s)
{
    uint64_t a,b; struct Text title,language;
    if (!vive_probe_mkv_child(p->bytes,p->size,p->tracks_cursor,p->tracks_end,0xae,&p->tracks_cursor,&a,&b) || !a ||
        !vive_probe_mkv_track_info(p->bytes,p->size,a,b,&s->uid,&s->flags) ||
        !field(p,a,b,0x536e,&title) || !field(p,a,b,0x22b59c,&language)) return false;
    if (!language.data) language=literal("eng");
    if (language.len==3 && !memcmp(language.data,"und",3)) language.data=NULL;
    return put(&s->tags,literal("language"),language) && put(&s->tags,literal("title"),title);
}
bool probe_mkv_collect_tags(struct Probe *p)
{
    uint64_t cursor=p->tags_start,limit=p->tags_end;
    while (cursor<limit) {
        uint64_t a,b,uid;
        if (!vive_probe_mkv_child(p->bytes,p->size,cursor,limit,0x7373,&cursor,&a,&b)) return false;
        if (!a) break;
        if (!vive_probe_mkv_target(p->bytes,p->size,a,b,&uid)) return false;
        struct Tags *tags=uid==0 ? &p->tags : NULL;
        for (size_t i=0;uid && i<p->stream_count;i++) if (p->streams[i].uid==uid) tags=&p->streams[i].tags;
        if (!tags) continue;
        for (uint64_t item=a;item<b;) {
            uint64_t start,end; struct Text name,value;
            if (!vive_probe_mkv_child(p->bytes,p->size,item,b,0x67c8,&item,&start,&end)) return false;
            if (!start) break;
            if (!field(p,start,end,0x45a3,&name) || !field(p,start,end,0x4487,&value) || !put(tags,name,value)) return false;
        }
    }
    return true;
}

extern bool vive_probe_wave_meta(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_wave_tag(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool probe_wave_tags(struct Probe *p,uint64_t data_at,uint64_t *declared)
{
    static const struct { const char *wire,*field; } fields[]={
        {"IART","artist"},{"ICMT","comment"},{"ICOP","copyright"},{"ICRD","date"},{"IGNR","genre"},
        {"ILNG","language"},{"INAM","title"},{"IPRD","album"},{"IPRT","track"},{"ITRK","track"},
        {"ISFT","encoder"},{"ISMP","timecode"},{"ITCH","encoded_by"}};
    uint64_t cursor,limit;
    if (!vive_probe_wave_meta(p->bytes,p->size,data_at,declared,&cursor,&limit)) return false;
    while (cursor<limit) {
        uint64_t key_at=cursor,at,len;
        if (!vive_probe_wave_tag(p->bytes,p->size,cursor,limit,&cursor,&at,&len)) return false;
        struct Text key={p->bytes+key_at,4},value={p->bytes+at,len};
        for (size_t i=0;i<sizeof(fields)/sizeof(*fields);i++) if (!memcmp(key.data,fields[i].wire,4)) {
            key=literal(fields[i].field); break;
        }
        if (!put(&p->tags,key,value)) return false;
    }
    return true;
}
