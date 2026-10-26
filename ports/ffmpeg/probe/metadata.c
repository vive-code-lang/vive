/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "probe.h"
#include <stdlib.h>
#include <string.h>
#include <strings.h>

extern bool vive_probe_mkv_metadata(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_mkv_child(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_mkv_text(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_mkv_target(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_mkv_track_info(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *);

extern bool vive_probe_segment_section(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_chapter_atom(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_chapter_end(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_wave_chapter_section(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_wave_cue(const uint8_t *,size_t,uint64_t *,uint64_t *);
extern bool vive_probe_wave_label(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);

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
            tags->items[i]=tags->items[--tags->count]; break;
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
    return vive_probe_mkv_metadata(p->bytes,p->size,media,&a,&b) &&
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
static struct Chapter *find_chapter(struct Probe *p,uint64_t uid)
{
    for (size_t i=0;i<p->chapter_count;i++) if (p->chapters[i].id==uid) return p->chapters+i;
    return NULL;
}
static bool set_chapter(struct Probe *p,uint64_t uid,int64_t start,int64_t end,struct Text title)
{
    struct Chapter *c=NULL;
    if (!p->chapter_count) p->chapter_ids_ordered=true;
    else if (!p->chapter_ids_ordered || (int64_t)p->chapters[p->chapter_count-1].id>=(int64_t)uid) {
        c=find_chapter(p,uid);
        if (!c) p->chapter_ids_ordered=false;
    }
    if (!c) {
        if (p->chapter_count==p->chapter_capacity) {
            size_t n=p->chapter_capacity ? p->chapter_capacity*2 : 8;
            if (n<p->chapter_capacity || n>SIZE_MAX/sizeof(*c)) return false;
            void *mem=realloc(p->chapters,n*sizeof(*c));
            if (!mem) return false;
            p->chapters=mem; p->chapter_capacity=n;
        }
        c=&p->chapters[p->chapter_count++]; *c=(struct Chapter){.id=uid};
    }
    c->start=start; c->end=end; c->tags.count=0;
    return put(&c->tags,literal("title"),title);
}
bool probe_mkv_chapters(struct Probe *p)
{
    p->chapter_rate=1000000000;
    uint64_t cursor=0,previous=0;
    for (;;) {
        uint64_t edition_at,chapter_end;
        if (!vive_probe_segment_section(p->bytes,p->size,cursor,p->media_start,!p->pipe,0x1043a770,&cursor,&edition_at,&chapter_end)) return false;
        if (!edition_at) return true;
        while (edition_at<chapter_end) {
            uint64_t atom_at,edition_end;
            if (!vive_probe_mkv_child(p->bytes,p->size,edition_at,chapter_end,0x45b9,&edition_at,&atom_at,&edition_end)) return false;
            if (!atom_at) break;
            while (atom_at<edition_end) {
                uint64_t a,b,id,start,end,title,length;
                if (!vive_probe_mkv_child(p->bytes,p->size,atom_at,edition_end,0xb6,&atom_at,&a,&b)) return false;
                if (!a) break;
                if (!vive_probe_chapter_atom(p->bytes,p->size,a,b,previous,&id,&start,&end,&previous,&title,&length)) return false;
                struct Text text={title ? p->bytes+title : NULL,length};
                if (id && !set_chapter(p,id,(int64_t)start,(int64_t)end,text)) return false;
            }
        }
    }
}
bool probe_wave_chapters(struct Probe *p,uint64_t data_at,uint64_t data_size)
{
    p->chapter_rate=p->streams[0].first;
    uint64_t cursor=12,fmt=0;
    for (;;) {
        uint64_t action,start,end;
        if (!vive_probe_wave_chapter_section(p->bytes,p->size,cursor,data_at,data_size,p->pipe,fmt,&cursor,&fmt,&action,&start,&end)) return false;
        if (!action) return true;
        if (action==1) {
            for (uint64_t at=start;at<end;at+=24) {
                uint64_t id,stamp;
                if (!vive_probe_wave_cue(p->bytes+at,24,&id,&stamp) ||
                    !set_chapter(p,id,(int64_t)stamp,NO_TS,(struct Text){0})) return false;
            }
        } else if (p->chapter_count) {
            while (start<end) {
                uint64_t id,at,len;
                if (!vive_probe_wave_label(p->bytes,p->size,start,end,&start,&id,&at,&len)) return false;
                if (!at) break;
                struct Chapter *c=find_chapter(p,id);
                if (c && !put(&c->tags,literal("title"),(struct Text){p->bytes+at,len})) return false;
            }
        }
    }
}
static int chapter_order(const void *a,const void *b)
{
    const struct Chapter *x=*(const struct Chapter *const *)a,*y=*(const struct Chapter *const *)b;
    if (x->start!=y->start) return x->start<y->start ? -1 : 1;
    int64_t xi=(int64_t)x->id,yi=(int64_t)y->id;
    return (xi>yi)-(xi<yi);
}
bool probe_chapter_ends(struct Probe *p)
{
    struct Chapter **order=malloc(p->chapter_count*sizeof(*order));
    if (!order) return false;
    for (size_t i=0;i<p->chapter_count;i++) order[i]=p->chapters+i;
    qsort(order,p->chapter_count,sizeof(*order),chapter_order);
    bool ok=true;
    for (size_t i=0;i<p->chapter_count;i++) if (order[i]->end==NO_TS) {
        uint64_t end,next=i+1<p->chapter_count ? (uint64_t)order[i+1]->start : (uint64_t)NO_TS;
        ok=vive_probe_chapter_end((uint64_t)order[i]->start,next,(uint64_t)p->start_us,(uint64_t)p->duration_us,p->chapter_rate,&end);
        if (!ok) break;
        order[i]->end=(int64_t)end;
    }
    free(order); return ok;
}
static bool read_tag_group(struct Probe *p,uint64_t cursor,uint64_t limit)
{
    while (cursor<limit) {
        uint64_t a,b,scope,uid;
        if (!vive_probe_mkv_child(p->bytes,p->size,cursor,limit,0x7373,&cursor,&a,&b)) return false;
        if (!a) break;
        if (!vive_probe_mkv_target(p->bytes,p->size,a,b,&scope,&uid)) return false;
        struct Tags *tags=NULL;
        if (scope==0) tags=&p->tags;
        if (scope==1) for (size_t i=0;i<p->stream_count;i++) if (p->streams[i].uid==uid) { tags=&p->streams[i].tags; break; }
        if (scope==2) { struct Chapter *c=find_chapter(p,uid); if (c) tags=&c->tags; }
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
bool probe_mkv_collect_tags(struct Probe *p)
{
    for (uint64_t cursor=0;;) {
        uint64_t a,b;
        if (!vive_probe_segment_section(p->bytes,p->size,cursor,p->media_start,!p->pipe,0x1254c367,&cursor,&a,&b)) return false;
        if (!a) return true;
        if (!read_tag_group(p,a,b)) return false;
    }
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

extern bool vive_probe_aiff_text(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool probe_aiff_tags(struct Probe *p,uint64_t end)
{
    static const char *keys[]={"title","author","copyright","comment"};
    for (uint64_t cursor=12; cursor<end;) {
        uint64_t key,at,length;
        if (!vive_probe_aiff_text(p->bytes,p->size,cursor,end,&cursor,&key,&at,&length)) return false;
        if (!key) break;
        if (!put(&p->tags,literal(keys[key-5]),(struct Text){p->bytes+at,length})) return false;
    }
    return true;
}
