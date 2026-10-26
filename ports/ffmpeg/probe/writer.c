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
    [MPEG4]={"mpeg4","MPEG-4 part 2",NULL},
    [AVC]={"h264","H.264 / AVC / MPEG-4 AVC / MPEG-4 part 10",NULL},
    [FLAC]={"flac","FLAC (Free Lossless Audio Codec)",NULL},
    [S8]={"pcm_s8","PCM signed 8-bit","u8"},
    [F32BE]={"pcm_f32be","PCM 32-bit floating point big-endian","flt"},
    [F64BE]={"pcm_f64be","PCM 64-bit floating point big-endian","dbl"}
};
struct Object {
    FILE *out;
    const char *fields;
    bool comma;
    const struct Options *options;
    const char *prefix;
    bool emitted;
    const char *section,*child;
    size_t index;
};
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
static void text_byte(struct Object *o,unsigned c);
static void ini_byte(FILE *out,unsigned c)
{
    switch (c) {
    case '\b': fputs("\\b",out); return;
    case '\f': fputs("\\f",out); return;
    case '\n': fputs("\\n",out); return;
    case '\r': fputs("\\r",out); return;
    case '\t': fputs("\\t",out); return;
    case '\\': case '#': case '=': case ':': fputc('\\',out); break;
    default: if (c<32) { fprintf(out,"\\x00%02x",c); return; }
    }
    fputc((int)c,out);
}
static void field_byte(struct Object *o,unsigned c)
{
    if (o->options->writer==INI_WRITER) { ini_byte(o->out,c); return; }
    if (o->options->writer==FLAT_WRITER && !(c>='0' && c<='9') && !(c>='a' && c<='z') && !(c>='A' && c<='Z')) c='_';
    fputc((int)c,o->out);
}
static void path(const struct Object *o)
{
    char sep=o->options->separator;
    if (o->index!=SIZE_MAX && o->options->hierarchical) fprintf(o->out,"%ss%c",o->section,sep);
    fputs(o->section,o->out);
    if (o->index!=SIZE_MAX) fprintf(o->out,"%c%zu",sep,o->index);
    if (o->child) fprintf(o->out,"%c%s",sep,o->child);
}
static void ini_header(const struct Object *o)
{ fputc('[',o->out); path(o); fputs("]\n",o->out); }
static void write_text(struct Object *o,struct Text text,bool raw)
{
    static const uint8_t replacement[]={0xef,0xbf,0xbd};
    static const uint32_t minimum[]={0x80,0x800,0x10000,0x200000,0x4000000};
    for (size_t i=0;i<text.len;) {
        const uint8_t *p=text.data+i;
        unsigned lead=*p;
        size_t width=1; bool valid=lead<128;
        if (lead>=0xc0 && lead<0xfe) {
            width=lead<0xe0 ? 2 : lead<0xf0 ? 3 : lead<0xf8 ? 4 : lead<0xfc ? 5 : 6;
            uint32_t cp=lead&((1u<<(7-width))-1);
            size_t j=1;
            while (j<width && j<text.len-i && (p[j]&0xc0)==0x80) { cp=(cp<<6)|(p[j]&63); j++; }
            if (j!=width) width=1;
            else valid=cp>=minimum[width-2] && cp<=0x10ffff &&
                       (cp<0xd800 || cp>0xdfff) && cp!=0xfffe && cp!=0xffff;
        }
        i+=width;
        if (!valid) { p=replacement; width=sizeof(replacement); }
        if (raw) for (size_t j=0;j<width;j++) field_byte(o,p[j]);
        else for (size_t j=0;j<width;j++) text_byte(o,p[j]);
    }
}
static void quoted_text(FILE *out,struct Text text)
{
    struct Object o={.out=out};
    fputc('"',out); write_text(&o,text,false); fputc('"',out);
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
static bool json(const struct Object *o) { return !o->options || o->options->writer==JSON_WRITER; }
static bool key(struct Object *o,struct Text k)
{
    if ((o->options && o->options->optional==0) || !named(o->fields,k.data,k.len)) return false;
    o->emitted=true;
    if (json(o)) {
        if (o->comma) fputc(',',o->out);
        quoted_text(o->out,k); fputc(':',o->out);
    } else {
        const struct Options *w=o->options;
        if (w->writer==FLAT_WRITER) { path(o); fputc(w->separator,o->out); }
        if (w->writer==COMPACT_WRITER && o->comma) fputc(w->separator,o->out);
        if (!w->no_keys) {
            if (o->prefix && w->writer!=FLAT_WRITER && w->writer!=INI_WRITER) fputs(o->prefix,o->out);
            write_text(o,k,true); fputc('=',o->out);
        }
    }
    o->comma=true; return true;
}
static bool name(struct Object *o,const char *k)
{ return key(o,(struct Text){(const uint8_t *)k,strlen(k)}); }
static void end_field(struct Object *o)
{ if (!json(o) && o->options->writer!=COMPACT_WRITER) fputc('\n',o->out); }
static void text_byte(struct Object *o,unsigned c)
{
    if (json(o)) { quoted_byte(o->out,c); return; }
    if (o->options->writer==INI_WRITER) { ini_byte(o->out,c); return; }
    if (o->options->writer==FLAT_WRITER) {
        if (c=='\n' || c=='\r') { fputc('\\',o->out); c=c=='\n' ? 'n' : 'r'; }
        else if (c=='\\' || c=='"' || c=='`' || c=='$') fputc('\\',o->out);
    }
    if (o->options->writer==COMPACT_WRITER) {
        enum Escape mode=o->options->escape;
        if (mode==CSV_ESCAPE && c=='"') fputc('"',o->out);
        if (mode==C_ESCAPE) {
            const char *special="\b\f\n\r\\"; const char *esc=strchr(special,(char)c);
            if (c && esc) { fputc('\\',o->out); fputc("bfnr\\"[esc-special],o->out); return; }
            if (c==(unsigned char)o->options->separator) fputc('\\',o->out);
        }
    }
    fputc((int)c,o->out);
}
static void value(struct Object *o,struct Text t)
{
    if (json(o)) { quoted_text(o->out,t); return; }
    bool quote=o->options->writer==FLAT_WRITER;
    if (o->options->writer==COMPACT_WRITER && o->options->escape==CSV_ESCAPE) {
        for (size_t i=0;i<t.len;i++) if (t.data[i]=='\n' || t.data[i]=='\r' || t.data[i]=='"' || t.data[i]==(unsigned char)o->options->separator) { quote=true; break; }
    }
    if (quote) fputc('"',o->out);
    write_text(o,t,false);
    if (quote) fputc('"',o->out);
}
static struct Object nested(struct Object *o,const char *json_key,const char *compact_key,const char *default_key,const char *fields)
{
    struct Object child=*o; child.fields=fields;
    if (json(o)) {
        if (o->comma) fputc(',',o->out);
        o->comma=true; string(o->out,json_key); fputs(":{",o->out); child.comma=false;
    } else if (o->options->writer==FLAT_WRITER || o->options->writer==INI_WRITER) {
        child.child=json_key; child.emitted=false;
        if (o->options->writer==INI_WRITER) { if (o->emitted) fputc('\n',o->out); ini_header(&child); }
    } else child.prefix=o->options->writer==DEFAULT_WRITER ? default_key : compact_key;
    return child;
}
static void end_nested(struct Object *o,struct Object *child)
{ if (json(o)) fputc('}',o->out); else { o->comma=child->comma; o->emitted=(o->options->writer==INI_WRITER) || child->emitted; } }
static void tags(struct Object *o,const struct Tags *tags,const char *fields)
{
    if (!tags->count) return;
    struct Object t=nested(o,"tags","tag:","TAG:",fields);
    for (size_t i=0;i<tags->count;i++) if (key(&t,tags->items[i].key)) {
        value(&t,tags->items[i].value); end_field(&t);
    }
    end_nested(o,&t);
}
static void str(struct Object *o,const char *k,const char *s)
{ if (name(o,k)) { value(o,(struct Text){(const uint8_t *)s,strlen(s)}); end_field(o); } }
static void num(struct Object *o,const char *k,uint64_t v)
{ if (name(o,k)) { fprintf(o->out,"%" PRIu64,v); end_field(o); } }
static void number_string(struct Object *o,const char *k,uint64_t v)
{ char buf[32]; snprintf(buf,sizeof(buf),"%" PRIu64,v); str(o,k,buf); }
static void optional(struct Object *o,const char *k,const char *v)
{ if (o->options->optional==1 || (o->options->optional==-1 && !json(o))) str(o,k,v); }
static void missing(struct Object *o,const char *k) { optional(o,k,"N/A"); }
static void timestamp(struct Object *o,const char *k,int64_t v,uint64_t num,uint64_t den)
{
    if (v==NO_TS) { missing(o,k); return; }
    char buf[64]; snprintf(buf,sizeof(buf),"%.6f",(double)v*((double)num/(double)den)); str(o,k,buf);
}
static void ticks(struct Object *o,const char *k,int64_t v)
{ if (v==NO_TS) missing(o,k); else if (name(o,k)) { fprintf(o->out,"%" PRId64,v); end_field(o); } }
static void dump(struct Object *o,const char *k,const uint8_t *p,size_t n)
{
    if (!name(o,k)) return;
    bool quote=json(o) || o->options->writer==FLAT_WRITER || (o->options->writer==COMPACT_WRITER && o->options->escape==CSV_ESCAPE);
    if (quote) fputc('"',o->out);
    text_byte(o,'\n');
    for (size_t i=0;i<n;i+=16) {
        size_t count=n-i<16 ? n-i : 16;
        char at[32]; int length=snprintf(at,sizeof(at),"%08zx: ",i);
        for (int j=0;j<length;j++) text_byte(o,(unsigned char)at[j]);
        for (size_t j=0;j<16;j++) {
            if (j<count) { unsigned b=p[i+j]; text_byte(o,"0123456789abcdef"[b>>4]); text_byte(o,"0123456789abcdef"[b&15]); }
            else { text_byte(o,' '); text_byte(o,' '); }
            if (j%2==1) text_byte(o,' ');
        }
        text_byte(o,' ');
        for (size_t j=0;j<count;j++) { unsigned c=p[i+j]; text_byte(o,c>=32 && c<=126 ? c : '.'); }
        text_byte(o,'\n');
    }
    if (quote) fputc('"',o->out);
    end_field(o);
}
static const char *type(const struct Stream *s) { return s->video ? "video" : "audio"; }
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
    if (p->streams[index].video!=video) return false;
    if (!selector[1]) return true;
    size_t ordinal=0;
    for (size_t i=0;i<index;i++) ordinal+=(p->streams[i].video==video);
    return ordinal==(size_t)strtoull(selector+2,NULL,10);
}
static void packet(struct Object *o,const struct Probe *p,const struct Packet *q,const struct Options *opts)
{
    const struct Stream *s=&p->streams[q->stream];
    str(o,"codec_type",type(s)); num(o,"stream_index",q->stream);
    ticks(o,"pts",q->pts); timestamp(o,"pts_time",q->pts,s->time_num,s->time_den);
    ticks(o,"dts",q->dts); timestamp(o,"dts_time",q->dts,s->time_num,s->time_den);
    int64_t dt=q->duration ? q->duration : NO_TS;
    ticks(o,"duration",dt); timestamp(o,"duration_time",dt,s->time_num,s->time_den);
    number_string(o,"size",q->size); number_string(o,"pos",q->pos); str(o,"flags",q->key ? "K__" : "___");
    if (opts->data) dump(o,"data",p->bytes+q->at,q->size);
}
static void disposition(struct Object *o,uint64_t flags,const char *fields)
{
    const char *names[]={"default","dub","original","comment","lyrics","karaoke","forced",
        "hearing_impaired","visual_impaired","clean_effects","attached_pic","timed_thumbnails",
        "non_diegetic","captions","descriptions","metadata","dependent","still_image","multilayer"};
    struct Object d=nested(o,"disposition","disposition:","DISPOSITION:",fields);
    for (size_t i=0;i<sizeof(names)/sizeof(*names);i++) num(&d,names[i],(flags>>i)&1);
    end_nested(o,&d);
}
static const char *profiles[]={"Simple Profile","Simple Scalable Profile","Core Profile","Main Profile",
    "N-bit Profile","Scalable Texture Profile","Simple Face Animation Profile","Basic Animated Texture Profile",
    "Hybrid Profile","Advanced Real Time Simple Profile","Code Scalable Profile","Advanced Coding Profile",
    "Advanced Core Profile","Advanced Scalable Texture Profile","Simple Studio Profile","Advanced Simple Profile"};
static const char *avc_profile(const struct Stream *s)
{
    switch (s->profile) {
    case 66: return s->constraints&0x40 ? "Constrained Baseline" : "Baseline";
    case 77: return "Main"; case 88: return "Extended"; case 100: return "High";
    case 110: return s->constraints&0x10 ? "High 10 Intra" : "High 10";
    case 122: return s->constraints&0x10 ? "High 4:2:2 Intra" : "High 4:2:2";
    case 244: return s->constraints&0x10 ? "High 4:4:4 Intra" : "High 4:4:4 Predictive";
    case 44: return "CAVLC 4:4:4"; case 118: return "Multiview High"; case 128: return "Stereo High";
    default: return NULL;
    }
}
static void stream(struct Object *o,const struct Probe *p,size_t i,const struct Options *opts)
{
    const struct Stream *s=&p->streams[i]; const struct CodecName *c=&codecs[s->codec]; char buf[100];
    num(o,"index",i); str(o,"codec_name",c->name); str(o,"codec_long_name",c->long_name);
    const char *profile=s->codec==AVC ? avc_profile(s) : s->codec==MPEG4 && s->profile<16 ? profiles[s->profile] : NULL;
    if (profile) str(o,"profile",profile);
    else optional(o,"profile","unknown");
    str(o,"codec_type",type(s));
    size_t at=0;
    for (unsigned i=0;i<4;i++) {
        unsigned c=(unsigned)((s->tag>>(8*i))&255);
        if (c>=32 && c<=126) buf[at++]=(char)c;
        else at+=(size_t)snprintf(buf+at,sizeof(buf)-at,"[%u]",c);
    }
    buf[at]=0; str(o,"codec_tag_string",buf);
    snprintf(buf,sizeof(buf),"0x%04" PRIx64,s->tag); str(o,"codec_tag",buf);
    if (s->video) {
        if (s->codec==AVC) {
            snprintf(buf,sizeof(buf),"avc1.%02" PRIx64 "%02" PRIx64 "%02" PRIx64,s->profile,s->constraints,s->level);
            str(o,"mime_codec_string",buf);
        } else str(o,"mime_codec_string","mp4v.20");
        num(o,"width",s->first); num(o,"height",s->second);
        num(o,"coded_width",s->first); num(o,"coded_height",s->second); num(o,"has_b_frames",s->reorder);
        if (profile) num(o,"level",s->level);
        if (s->codec==AVC) { str(o,"is_avc","true"); number_string(o,"nal_length_size",s->nal_width); }
        if (s->fps_den || s->packet_count==1) {
            snprintf(buf,sizeof(buf),"%" PRIu64 "/%" PRIu64,s->fps_num,s->fps_den);
            char nominal[100];
            snprintf(nominal,sizeof(nominal),"%" PRIu64 "/%" PRIu64,s->time_den,s->time_num);
            str(o,"r_frame_rate",s->fps_den ? buf : nominal);
            str(o,"avg_frame_rate",buf);
        }
    } else {
        if (s->codec==FLAC) str(o,"mime_codec_string","flac");
        str(o,"sample_fmt",s->codec==FLAC ? (s->raw_bits<=16 ? "s16" : "s32") : c->sample_fmt); number_string(o,"sample_rate",s->first); num(o,"channels",s->second);
        const char *channels=s->layout_name ? s->layout_name : layout(s->mask); if (channels) str(o,"channel_layout",channels);
        else if (p->format==AIFF) optional(o,"channel_layout","unknown");
        num(o,"bits_per_sample",s->bits); num(o,"initial_padding",0);
        if (p->format==AIFF) missing(o,"id");
        str(o,"r_frame_rate","0/0"); str(o,"avg_frame_rate","0/0");
    }
    snprintf(buf,sizeof(buf),"%" PRIu64 "/%" PRIu64,s->time_num,s->time_den); str(o,"time_base",buf);
    ticks(o,"start_pts",s->start); timestamp(o,"start_time",s->start,s->time_num,s->time_den);
    ticks(o,"duration_ts",s->duration); timestamp(o,"duration",s->duration,s->time_num,s->time_den);
    if (s->bits) number_string(o,"bit_rate",s->first*s->second*s->bits);
    else missing(o,"bit_rate");
    if (p->format==AIFF) missing(o,"max_bit_rate");
    if (s->raw_bits) number_string(o,"bits_per_raw_sample",s->raw_bits);
    else if (p->format==AIFF) missing(o,"bits_per_raw_sample");
    if (s->frames) number_string(o,"nb_frames",s->frames);
    else if (p->format==AIFF) missing(o,"nb_frames");
    if (p->format==AIFF) missing(o,"nb_read_frames");
    if ((opts->count || opts->section[PACKET]) && s->packet_count) number_string(o,"nb_read_packets",s->packet_count);
    else missing(o,"nb_read_packets");
    if (opts->data) dump(o,"extradata",p->bytes+s->private_at,s->private_size);
    if (s->private_size) num(o,"extradata_size",s->private_size);
    bool all=(!opts->show_entries || (opts->section[STREAM] && !opts->entries[STREAM]));
    if (all || opts->extra[2]) disposition(o,s->flags,opts->disposition_entries);
    if (all || opts->extra[0]) tags(o,&s->tags,opts->tag_entries[0]);
}
static void format(struct Object *o,const struct Probe *p,const struct Options *opts)
{
    str(o,"filename",!strcmp(opts->path,"-") ? "fd:" : opts->path); num(o,"nb_streams",p->stream_count);
    num(o,"nb_programs",0); num(o,"nb_stream_groups",0); str(o,"format_name",p->format==WAVE ? "wav" : p->format==AIFF ? "aiff" : "matroska,webm");
    str(o,"format_long_name",p->format==WAVE ? "WAV / WAVE (Waveform Audio)" : p->format==AIFF ? "Audio IFF" : "Matroska / WebM");
    timestamp(o,"start_time",p->start_us,1,1000000); timestamp(o,"duration",p->duration_us,1,1000000);
    if (!p->pipe) number_string(o,"size",p->size); else missing(o,"size");
    if (p->bit_rate) number_string(o,"bit_rate",p->bit_rate); else missing(o,"bit_rate");
    num(o,"probe_score",p->score);
    if (!opts->show_entries || (opts->section[FORMAT] && !opts->entries[FORMAT]) || opts->extra[1]) tags(o,&p->tags,opts->tag_entries[1]);
}
static struct Object row(FILE *out,const struct Options *w,const char *section,const char *upper,const char *fields,size_t index)
{
    struct Object o={.out=out,.fields=fields,.options=w,.section=section,.index=index};
    if (w->writer==JSON_WRITER) fputc('{',out);
    else if (w->writer==INI_WRITER) { if (index && index!=SIZE_MAX) fputc('\n',out); ini_header(&o); }
    else if (w->writer==DEFAULT_WRITER && !w->no_wrappers) fprintf(out,"[%s]\n",upper);
    else if (w->writer==COMPACT_WRITER && w->print_section) { fputs(section,out); o.comma=true; }
    return o;
}
static void end_row(struct Object *o,const char *upper)
{
    if (json(o)) fputc('}',o->out);
    else if (o->options->writer==COMPACT_WRITER) {
        if (o->options->print_section && !o->emitted) fputc(o->options->separator,o->out);
        fputc('\n',o->out);
    }
    else if (o->options->writer==DEFAULT_WRITER && !o->options->no_wrappers) fprintf(o->out,"[/%s]\n",upper);
}
void probe_write_error(FILE *out,const struct Options *opts,int code,const char *message)
{
    const bool is_json=opts->writer==JSON_WRITER;
    if (is_json) fputc('{',out);
    else if (opts->writer==INI_WRITER) fputs("# ffprobe output\n\n",out);
    if (opts->section[ERROR_SECTION]) {
        if (is_json) fputs("\"error\":",out);
        struct Object o=row(out,opts,"error","ERROR",opts->entries[ERROR_SECTION],SIZE_MAX);
        ticks(&o,"code",code); str(&o,"string",message); end_row(&o,"ERROR");
    }
    if (is_json) fputs("}\n",out);
}
static void top(FILE *out,struct Object *root,const struct Options *opts,const char *title)
{
    if (opts->writer==JSON_WRITER) name(root,title);
    else if (opts->writer==INI_WRITER) { if (root->emitted) fputc('\n',out); root->emitted=true; }
}
bool probe_write(FILE *out,const struct Probe *p,const struct Options *opts)
{
    const bool is_json=opts->writer==JSON_WRITER;
    struct Object root={.out=out}; if (is_json) fputc('{',out); else if (opts->writer==INI_WRITER) fputs("# ffprobe output\n\n",out);
    if (opts->section[PACKET]) {
        top(out,&root,opts,"packets"); if (is_json) fputc('[',out);
        size_t index=0;
        for (size_t i=0;i<p->count;i++) if (selected(p,p->packets[i].stream,opts->selector)) {
            if (is_json && index) fputc(',',out);
            struct Object o=row(out,opts,"packet","PACKET",opts->entries[PACKET],index++);
            packet(&o,p,p->packets+i,opts); end_row(&o,"PACKET");
        }
        if (is_json) fputc(']',out);
    }
    if (opts->section[STREAM] || opts->extra[0] || opts->extra[2]) {
        if (opts->show_entries && opts->section[STREAM]) {
            top(out,&root,opts,"programs"); if (is_json) fputs("[]",out);
            top(out,&root,opts,"stream_groups"); if (is_json) fputs("[]",out);
        }
        top(out,&root,opts,"streams"); if (is_json) fputc('[',out);
        size_t index=0;
        for (size_t i=0;i<p->stream_count;i++) if (selected(p,i,opts->selector)) {
            if (is_json && index) fputc(',',out);
            struct Object o=row(out,opts,"stream","STREAM",opts->section[STREAM] ? opts->entries[STREAM] : "",index++);
            stream(&o,p,i,opts); end_row(&o,"STREAM");
        }
        if (is_json) fputc(']',out);
    }
    if (opts->section[CHAPTER] || opts->extra[3]) {
        top(out,&root,opts,"chapters"); if (is_json) fputc('[',out);
        char base[32]; snprintf(base,sizeof(base),"1/%" PRIu64,p->chapter_rate);
        for (size_t i=0;i<p->chapter_count;i++) {
            if (is_json && i) fputc(',',out);
            const struct Chapter *c=p->chapters+i;
            struct Object o=row(out,opts,"chapter","CHAPTER",opts->section[CHAPTER] ? opts->entries[CHAPTER] : "",i);
            if (name(&o,"id")) { fprintf(o.out,"%" PRId64,(int64_t)c->id); end_field(&o); }
            str(&o,"time_base",base); ticks(&o,"start",c->start); timestamp(&o,"start_time",c->start,1,p->chapter_rate);
            ticks(&o,"end",c->end); timestamp(&o,"end_time",c->end,1,p->chapter_rate);
            if (!opts->show_entries || (opts->section[CHAPTER] && !opts->entries[CHAPTER]) || opts->extra[3])
                tags(&o,&c->tags,opts->tag_entries[2]);
            end_row(&o,"CHAPTER");
        }
        if (is_json) fputc(']',out);
    }
    if (opts->section[FORMAT] || opts->extra[1]) {
        top(out,&root,opts,"format");
        struct Object o=row(out,opts,"format","FORMAT",opts->section[FORMAT] ? opts->entries[FORMAT] : "",SIZE_MAX);
        format(&o,p,opts); end_row(&o,"FORMAT");
    }
    if (is_json) fputs("}\n",out);
    return !ferror(out);
}
