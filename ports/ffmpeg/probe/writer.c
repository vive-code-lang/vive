/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "probe.h"
#include <inttypes.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>

struct CodecName { const char *name,*long_name,*sample_fmt; };
static const struct CodecName codecs[] = {
    [U8]={"pcm_u8","PCM unsigned 8-bit","u8"},
    [S16LE]={"pcm_s16le","PCM signed 16-bit little-endian","s16"},
    [S24LE]={"pcm_s24le","PCM signed 24-bit little-endian","s32"},
    [S32LE]={"pcm_s32le","PCM signed 32-bit little-endian","s32"},
    [ALAW]={"pcm_alaw","PCM A-law / G.711 A-law","s16"},
    [MULAW]={"pcm_mulaw","PCM mu-law / G.711 mu-law","s16"},
    [S16BE]={"pcm_s16be","PCM signed 16-bit big-endian","s16"},
    [S24BE]={"pcm_s24be","PCM signed 24-bit big-endian","s32"},
    [S32BE]={"pcm_s32be","PCM signed 32-bit big-endian","s32"},
    [MPEG4]={"mpeg4","MPEG-4 part 2",NULL}
};
struct Object { FILE *out; const char *fields; bool comma; };
static void quoted_byte(FILE *out,unsigned c)
{
    switch (c) {
    case '"': case '\\': fputc('\\',out); fputc((int)c,out); break;
    case '\b': fputs("\\b",out); break;
    case '\f': fputs("\\f",out); break;
    case '\n': fputs("\\n",out); break;
    case '\r': fputs("\\r",out); break;
    case '\t': fputs("\\t",out); break;
    default: if (c<32) fprintf(out,"\\u%04x",c); else fputc((int)c,out);
    }
}
static void quoted_text(FILE *out,struct Text text)
{
    fputc('"',out);
    for (size_t i=0;i<text.len;) {
        unsigned c=text.data[i++];
        if (c<128) { quoted_byte(out,c); continue; }
        size_t length=c>=0xc2 && c<=0xdf ? 2 : c>=0xe0 && c<=0xef ? 3 : c>=0xf0 && c<=0xf4 ? 4 : 0;
        if (!length || length-1>text.len-i) continue;
        unsigned first=text.data[i];
        if ((c==0xe0 && first<0xa0) || (c==0xed && first>0x9f) ||
            (c==0xf0 && first<0x90) || (c==0xf4 && first>0x8f)) continue;
        size_t j=0; while (j<length-1 && (text.data[i+j]&0xc0)==0x80) j++;
        if (j==length-1) { fwrite(text.data+i-1,1,length,out); i+=j; }
    }
    fputc('"',out);
}
static void string(FILE *out,const char *s)
{ quoted_text(out,(struct Text){(const uint8_t *)s,strlen(s)}); }
static bool named(const char *fields,const uint8_t *key,size_t n)
{
    if (!fields) return true;
    for (const char *at=fields;;) {
        const char *comma=strchr(at,','); size_t len=comma ? (size_t)(comma-at) : strlen(at);
        if (len==n && !strncasecmp((const char *)key,at,n)) return true;
        if (!comma) return false;
        at=comma+1;
    }
}
static bool name(struct Object *o,const char *key)
{
    if (!named(o->fields,(const uint8_t *)key,strlen(key))) return false;
    if (o->comma) fputc(',',o->out);
    o->comma=true; string(o->out,key); fputc(':',o->out); return true;
}
static void nested(struct Object *o,const char *key)
{
    if (o->comma) fputc(',',o->out);
    o->comma=true; string(o->out,key); fputs(":{",o->out);
}
static void tags(struct Object *o,const struct Tags *tags,const char *fields)
{
    if (!tags->count) return;
    nested(o,"tags"); bool first=true;
    for (size_t i=0;i<tags->count;i++) {
        struct Tag t=tags->items[i];
        if (!named(fields,t.key.data,t.key.len)) continue;
        if (!first) fputc(',',o->out);
        first=false; quoted_text(o->out,t.key); fputc(':',o->out); quoted_text(o->out,t.value);
    }
    fputc('}',o->out);
}
static void str(struct Object *o,const char *key,const char *s)
{ if (name(o,key)) string(o->out,s); }
static void num(struct Object *o,const char *key,uint64_t value)
{ if (name(o,key)) fprintf(o->out,"%" PRIu64,value); }
static void number_string(struct Object *o,const char *key,uint64_t value)
{ if (name(o,key)) fprintf(o->out,"\"%" PRIu64 "\"",value); }
static void timestamp(struct Object *o,const char *key,int64_t value,uint64_t num,uint64_t den)
{
    if (value!=NO_TS && name(o,key)) fprintf(o->out,"\"%.6f\"",(double)value*((double)num/(double)den));
}
static void ticks(struct Object *o,const char *key,int64_t value)
{ if (value!=NO_TS && name(o,key)) fprintf(o->out,"%" PRId64,value); }
static void dump(struct Object *o,const char *key,const uint8_t *p,size_t n)
{
    if (!name(o,key)) return;
    fputs("\"\\n",o->out);
    for (size_t i=0;i<n;i+=16) {
        size_t bytes=n-i<16 ? n-i : 16;
        fprintf(o->out,"%08zx: ",i);
        for (size_t j=0;j<16;j++) {
            if (j<bytes) fprintf(o->out,"%02x",p[i+j]); else fputs("  ",o->out);
            if (j%2==1) fputc(' ',o->out);
        }
        fputc(' ',o->out);
        for (size_t j=0;j<bytes;j++) { unsigned c=p[i+j]; quoted_byte(o->out,c>=32 && c<=126 ? c : '.'); }
        fputs("\\n",o->out);
    }
    fputc('"',o->out);
}
static const char *type(const struct Stream *s) { return s->codec==MPEG4 ? "video" : "audio"; }
static const char *layout(uint64_t mask)
{
    switch (mask) {
    case 4: return "mono"; case 3: return "stereo"; case 0xb: return "2.1";
    case 7: return "3.0"; case 0x103: return "3.0(back)"; case 0x107: return "4.0";
    case 0x33: return "quad"; case 0x37: return "5.0"; case 0x607: return "5.0(side)";
    case 0x3f: return "5.1"; case 0x60f: return "5.1(side)"; case 0x70f: return "6.1";
    case 0x63f: return "7.1"; default: return NULL;
    }
}
static bool selected(const struct Probe *p,size_t index,const char *selector)
{
    if (!selector) return true;
    if (*selector!='a' && *selector!='v') return index==(size_t)strtoull(selector,NULL,10);
    bool video=*selector=='v';
    if ((p->streams[index].codec==MPEG4)!=video) return false;
    if (!selector[1]) return true;
    size_t ordinal=0;
    for (size_t i=0;i<index;i++) ordinal+=((p->streams[i].codec==MPEG4)==video);
    return ordinal==(size_t)strtoull(selector+2,NULL,10);
}
static void packet(struct Object *o,const struct Probe *p,const struct Packet *q,const struct Options *opts)
{
    const struct Stream *s=&p->streams[q->stream];
    str(o,"codec_type",type(s)); num(o,"stream_index",q->stream);
    ticks(o,"pts",q->pts); timestamp(o,"pts_time",q->pts,s->time_num,s->time_den);
    ticks(o,"dts",q->dts); timestamp(o,"dts_time",q->dts,s->time_num,s->time_den);
    if (q->duration) { ticks(o,"duration",q->duration); timestamp(o,"duration_time",q->duration,s->time_num,s->time_den); }
    number_string(o,"size",q->size); number_string(o,"pos",q->pos); str(o,"flags",q->key ? "K__" : "___");
    if (opts->data) dump(o,"data",p->bytes+q->at,q->size);
}
static void disposition(struct Object *o,uint64_t flags,const char *fields)
{
    const char *names[]={"default","dub","original","comment","lyrics","karaoke","forced",
        "hearing_impaired","visual_impaired","clean_effects","attached_pic","timed_thumbnails",
        "non_diegetic","captions","descriptions","metadata","dependent","still_image","multilayer"};
    nested(o,"disposition"); struct Object d={o->out,fields,false};
    for (size_t i=0;i<sizeof(names)/sizeof(*names);i++) num(&d,names[i],(flags>>i)&1);
    fputc('}',o->out);
}
static const char *profiles[]={"Simple Profile","Simple Scalable Profile","Core Profile","Main Profile",
    "N-bit Profile","Scalable Texture Profile","Simple Face Animation Profile","Basic Animated Texture Profile",
    "Hybrid Profile","Advanced Real Time Simple Profile","Code Scalable Profile","Advanced Coding Profile",
    "Advanced Core Profile","Advanced Scalable Texture Profile","Simple Studio Profile","Advanced Simple Profile"};
static void stream(struct Object *o,const struct Probe *p,size_t i,const struct Options *opts)
{
    const struct Stream *s=&p->streams[i]; const struct CodecName *c=&codecs[s->codec]; char buf[100];
    num(o,"index",i); str(o,"codec_name",c->name); str(o,"codec_long_name",c->long_name); str(o,"codec_type",type(s));
    snprintf(buf,sizeof(buf),"[%" PRIu64 "][0][0][0]",s->tag); str(o,"codec_tag_string",buf);
    snprintf(buf,sizeof(buf),"0x%04" PRIx64,s->tag); str(o,"codec_tag",buf);
    if (s->codec==MPEG4) {
        if (s->profile<16) { str(o,"profile",profiles[s->profile]); num(o,"level",s->level); }
        str(o,"mime_codec_string","mp4v.20"); num(o,"width",s->first); num(o,"height",s->second);
        num(o,"coded_width",s->first); num(o,"coded_height",s->second); num(o,"has_b_frames",s->reordered);
        if (s->fps_den || s->packet_count==1) {
            snprintf(buf,sizeof(buf),"%" PRIu64 "/%" PRIu64,s->fps_num,s->fps_den);
            str(o,"avg_frame_rate",buf);
            if (!s->fps_den) snprintf(buf,sizeof(buf),"%" PRIu64 "/%" PRIu64,s->time_den,s->time_num);
            str(o,"r_frame_rate",buf);
        }
    } else {
        str(o,"sample_fmt",c->sample_fmt); number_string(o,"sample_rate",s->first); num(o,"channels",s->second);
        const char *channels=layout(s->mask); if (channels) str(o,"channel_layout",channels);
        num(o,"bits_per_sample",s->bits); num(o,"initial_padding",0);
        str(o,"r_frame_rate","0/0"); str(o,"avg_frame_rate","0/0");
    }
    snprintf(buf,sizeof(buf),"%" PRIu64 "/%" PRIu64,s->time_num,s->time_den); str(o,"time_base",buf);
    ticks(o,"start_pts",s->start); timestamp(o,"start_time",s->start,s->time_num,s->time_den);
    ticks(o,"duration_ts",s->duration); timestamp(o,"duration",s->duration,s->time_num,s->time_den);
    if (s->bits) number_string(o,"bit_rate",s->first*s->second*s->bits);
    if ((opts->count || opts->section[PACKET]) && s->packet_count) number_string(o,"nb_read_packets",s->packet_count);
    if (opts->data) dump(o,"extradata",p->bytes+s->private_at,s->private_size);
    if (s->private_size) num(o,"extradata_size",s->private_size);
    bool all=(!opts->show_entries || (opts->section[STREAM] && !opts->entries[STREAM]));
    if (all || opts->extra[2]) disposition(o,s->flags,opts->disposition_entries);
    if (all || opts->extra[0]) tags(o,&s->tags,opts->tag_entries[0]);
}
static void format(struct Object *o,const struct Probe *p,const struct Options *opts)
{
    str(o,"filename",!strcmp(opts->path,"-") ? "fd:" : opts->path); num(o,"nb_streams",p->stream_count);
    num(o,"nb_programs",0); num(o,"nb_stream_groups",0); str(o,"format_name",p->format==WAVE ? "wav" : "matroska,webm");
    str(o,"format_long_name",p->format==WAVE ? "WAV / WAVE (Waveform Audio)" : "Matroska / WebM");
    timestamp(o,"start_time",p->start_us,1,1000000); timestamp(o,"duration",p->duration_us,1,1000000);
    if (!p->pipe) number_string(o,"size",p->size);
    if (p->bit_rate) number_string(o,"bit_rate",p->bit_rate);
    num(o,"probe_score",p->score);
    if (!opts->show_entries || (opts->section[FORMAT] && !opts->entries[FORMAT]) || opts->extra[1]) tags(o,&p->tags,opts->tag_entries[1]);
}
bool probe_write(FILE *out,const struct Probe *p,const struct Options *opts)
{
    struct Object root={.out=out}; fputc('{',out);
    if (opts->section[PACKET]) {
        name(&root,"packets"); fputc('[',out); bool first=true;
        for (size_t i=0;i<p->count;i++) if (selected(p,p->packets[i].stream,opts->selector)) {
            if (!first) fputc(',',out); first=false; fputc('{',out);
            struct Object o={out,opts->entries[PACKET],false}; packet(&o,p,p->packets+i,opts); fputc('}',out);
        }
        fputc(']',out);
    }
    if (opts->section[STREAM] || opts->extra[0] || opts->extra[2]) {
        if (opts->show_entries && opts->section[STREAM]) { name(&root,"programs"); fputs("[]",out); name(&root,"stream_groups"); fputs("[]",out); }
        name(&root,"streams"); fputc('[',out); bool first=true;
        for (size_t i=0;i<p->stream_count;i++) if (selected(p,i,opts->selector)) {
            if (!first) fputc(',',out); first=false; fputc('{',out);
            struct Object o={out,opts->section[STREAM] ? opts->entries[STREAM] : "",false}; stream(&o,p,i,opts); fputc('}',out);
        }
        fputc(']',out);
    }
    if (opts->section[FORMAT] || opts->extra[1]) {
        name(&root,"format"); fputc('{',out); struct Object o={out,opts->section[FORMAT] ? opts->entries[FORMAT] : "",false}; format(&o,p,opts); fputc('}',out);
    }
    fputs("}\n",out); return !ferror(out);
}
