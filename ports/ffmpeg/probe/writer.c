/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "probe.h"
#include <inttypes.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
extern bool vive_probe_render_text(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_select_streams(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t);
extern bool vive_probe_quote(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_xml_token(uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_line_token(uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_probe_json_token(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_probe_named(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t *);
extern bool vive_probe_dump_line(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);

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
    bool emitted,open_tag,variable;
    const char *section,*child;
    size_t index,depth;
};
static const struct Options json_options={.writer=JSON_WRITER};

static void write_text(struct Object *o,struct Text text,bool field)
{
    const struct Options *w=o->options ? o->options : &json_options;
    uint8_t buffer[4096];
    uint64_t at=0,written;
    while (at<text.len) {
        if (!vive_probe_render_text(text.data,text.len,buffer,sizeof(buffer),at,w->writer,w->escape,
                                    (unsigned char)w->separator,field,&at,&written)) abort();
        if (fwrite(buffer,1,written,o->out)!=written) return;
    }
}
static void value(struct Object *o,struct Text t)
{
    const struct Options *w=o->options ? o->options : &json_options;
    uint64_t quote;
    if (!vive_probe_quote(t.data,t.len,w->writer,w->escape,(unsigned char)w->separator,&quote)) abort();
    if (quote) fputc('"',o->out);
    write_text(o,t,false);
    if (quote) fputc('"',o->out);
}
static void quoted_text(FILE *out,struct Text text)
{
    struct Object o={.out=out};
    value(&o,text);
}
static void string(FILE *out,const char *s)
{ quoted_text(out,(struct Text){(const uint8_t *)s,strlen(s)}); }
static bool named(const char *fields,const uint8_t *key,size_t n)
{
    if (!fields) return true;
    uint64_t yes;
    if (!vive_probe_named((const uint8_t *)fields,strlen(fields),key,n,&yes)) abort();
    return yes;
}
static bool json(const struct Object *o) { return !o->options || o->options->writer==JSON_WRITER; }
enum JSONEvent { DOC_OPEN, DOC_CLOSE, SECTION_PREFIX, ARRAY_OPEN, ARRAY_CLOSE, OBJECT_OPEN, OBJECT_CLOSE, FIELD_PREFIX, KEY_SEP };
static void json_token(FILE *out,const struct Options *opts,enum JSONEvent event,size_t depth,bool prior)
{
    uint8_t text[48]; uint64_t size;
    if (!vive_probe_json_token(text,sizeof(text),event,depth,prior,opts && (opts->writer_flags & 16),&size)) abort();
    if (size) fwrite(text,1,size,out);
}
static void section_name(FILE *out,const struct Options *opts,const char *name,size_t depth,bool prior)
{
    json_token(out,opts,SECTION_PREFIX,depth,prior);
    string(out,name);
    json_token(out,opts,KEY_SEP,depth,false);
}
enum XMLEvent { ELEMENT_OPEN,ELEMENT_CLOSE,EMPTY_END,OPEN_END,ATTRIBUTE_OPEN,ATTRIBUTE_CLOSE,TAG_OPEN,TAG_VALUE,TAG_CLOSE };
static void xml_token(FILE *out,enum XMLEvent event,const char *name,size_t length,size_t depth,bool flag)
{
    uint8_t text[128]; uint64_t size;
    if (!vive_probe_xml_token(text,sizeof(text),(const uint8_t *)name,length,event,depth,flag,&size)) abort();
    if (size) fwrite(text,1,size,out);
}
static void xml_element(FILE *out,enum XMLEvent event,const char *name,size_t depth,bool open)
{ xml_token(out,event,name,strlen(name),depth,open); }
static void xml_end(struct Object *o)
{
    if (o->open_tag) xml_token(o->out,EMPTY_END,NULL,0,0,false);
    else xml_element(o->out,ELEMENT_CLOSE,o->section,o->depth,false);
}
enum LineEvent { ROW_OPEN,ROW_CLOSE,FIELD_OPEN,FIELD_CLOSE,CHILD_OPEN };
static void line_token(struct Object *o,enum LineEvent event)
{
    uint8_t text[128]; uint64_t size,prior;
    const char *child=o->child ? o->child : "";
    const struct Options *w=o->options;
    if (!vive_probe_line_token(text,sizeof(text),(const uint8_t *)o->section,strlen(o->section),
                               (const uint8_t *)child,strlen(child),event,w->writer,w->writer_flags,
                               (unsigned char)w->separator,o->index,o->comma,o->emitted,&size,&prior)) abort();
    o->comma=prior;
    if (size) fwrite(text,1,size,o->out);
}
static bool key(struct Object *o,struct Text k)
{
    if ((o->options && o->options->optional==0) || !named(o->fields,k.data,k.len)) return false;
    o->emitted=true;
    if (json(o)) {
        json_token(o->out,o->options,FIELD_PREFIX,o->depth,o->comma);
        quoted_text(o->out,k); json_token(o->out,o->options,KEY_SEP,o->depth,false);
    } else if (o->options->writer==XML_WRITER) {
        if (o->variable) {
            xml_token(o->out,TAG_OPEN,NULL,0,o->depth+1,false);
            write_text(o,k,false);
            xml_token(o->out,TAG_VALUE,NULL,0,0,false);
        } else xml_token(o->out,ATTRIBUTE_OPEN,(const char *)k.data,k.len,o->depth,o->comma);
    } else {
        line_token(o,FIELD_OPEN);
        if (!(o->options->writer_flags & 1)) { write_text(o,k,true); fputc('=',o->out); }
    }
    o->comma=true; return true;
}
static bool name(struct Object *o,const char *k)
{ return key(o,(struct Text){(const uint8_t *)k,strlen(k)}); }
static void end_field(struct Object *o)
{
    if (o->options && o->options->writer==XML_WRITER) xml_token(o->out,o->variable ? TAG_CLOSE : ATTRIBUTE_CLOSE,NULL,0,0,false);
    else if (!json(o)) line_token(o,FIELD_CLOSE);
}
static struct Object nested(struct Object *o,const char *json_key,const char *fields)
{
    struct Object child=*o; child.fields=fields; child.child=json_key;
    if (json(o)) {
        section_name(o->out,o->options,json_key,o->depth,o->comma);
        json_token(o->out,o->options,OBJECT_OPEN,o->depth,false);
        o->comma=true; child.comma=false; child.depth++;
    } else if (o->options->writer==XML_WRITER) {
        if (o->open_tag) xml_token(o->out,OPEN_END,NULL,0,0,false);
        o->open_tag=false;
        child.comma=false; child.depth++; child.section=json_key;
        child.variable=!strcmp(json_key,"tags"); child.open_tag=!child.variable;
        xml_element(o->out,ELEMENT_OPEN,json_key,child.depth,child.variable);
    } else {
        line_token(&child,CHILD_OPEN);
        if (o->options->writer==FLAT_WRITER || o->options->writer==INI_WRITER) child.emitted=false;
    }
    return child;
}
static void end_nested(struct Object *o,struct Object *child)
{
    if (json(o)) json_token(o->out,o->options,OBJECT_CLOSE,o->depth,false);
    else if (o->options->writer==XML_WRITER) xml_end(child);
    else { o->comma=child->comma; o->emitted=(o->options->writer==INI_WRITER) || child->emitted; }
}
static void tags(struct Object *o,const struct Tags *tags,const char *fields)
{
    if (!tags->count) return;
    struct Object t=nested(o,"tags",fields);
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
{ if (o->options->optional==1 || (o->options->optional==-1 && !json(o) && o->options->writer!=XML_WRITER)) str(o,k,v); }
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
    const struct Options *w=o->options ? o->options : &json_options;
    uint8_t line[96];
    uint64_t quote,at=0,length;
    const struct Text newline={(const uint8_t *)"\n",1};
    if (!vive_probe_quote(newline.data,1,w->writer,w->escape,(unsigned char)w->separator,&quote)) abort();
    if (quote) fputc('"',o->out);
    write_text(o,newline,false);
    while (at<n) {
        if (!vive_probe_dump_line(p,n,line,sizeof(line),at,&at,&length)) abort();
        write_text(o,(struct Text){line,length},false);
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
    struct Object d=nested(o,"disposition",fields);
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
static struct Object row(FILE *out,const struct Options *w,const char *section,const char *fields,size_t index)
{
    struct Object o={.out=out,.fields=fields,.options=w,.section=section,.index=index};
    if (w->writer==JSON_WRITER) {
        o.depth=index==SIZE_MAX ? 2 : 3;
        if (index!=SIZE_MAX) json_token(out,w,SECTION_PREFIX,o.depth-1,index!=0);
        json_token(out,w,OBJECT_OPEN,o.depth-1,false);
    } else if (w->writer==XML_WRITER) {
        o.depth=index==SIZE_MAX ? 1 : 2; o.open_tag=true;
        xml_element(out,ELEMENT_OPEN,section,o.depth,false);
    }
    else line_token(&o,ROW_OPEN);
    return o;
}
static void end_row(struct Object *o)
{
    if (json(o)) json_token(o->out,o->options,OBJECT_CLOSE,o->depth-1,false);
    else if (o->options->writer==XML_WRITER) xml_end(o);
    else line_token(o,ROW_CLOSE);
}
static void document(FILE *out,const struct Options *opts,bool open)
{
    if (opts->writer==JSON_WRITER) json_token(out,opts,open ? DOC_OPEN : DOC_CLOSE,0,false);
    else if (opts->writer==XML_WRITER) {
        const char *tag=(opts->writer_flags & (32|64)) ? "ffprobe:ffprobe" : "ffprobe";
        if (open) {
            fputs("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n",out);
            fprintf(out,"<%s",tag);
            if ((opts->writer_flags & (32|64))) fputs(" xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\" "
                "xmlns:ffprobe=\"http://www.ffmpeg.org/schema/ffprobe\" "
                "xsi:schemaLocation=\"http://www.ffmpeg.org/schema/ffprobe ffprobe.xsd\"",out);
            fputs(">\n",out);
        } else fprintf(out,"</%s>\n",tag);
    } else if (open && opts->writer==INI_WRITER) fputs("# ffprobe output\n\n",out);
}
void probe_write_error(FILE *out,const struct Options *opts,int code,const char *message)
{
    const bool is_json=opts->writer==JSON_WRITER;
    document(out,opts,true);
    if (opts->section[ERROR_SECTION]) {
        if (is_json) section_name(out,opts,"error",1,false);
        struct Object o=row(out,opts,"error",opts->entries[ERROR_SECTION],SIZE_MAX);
        ticks(&o,"code",code); str(&o,"string",message); end_row(&o);
    }
    document(out,opts,false);
}
static void top(FILE *out,struct Object *root,const struct Options *opts,const char *title)
{
    if (opts->writer==JSON_WRITER) {
        section_name(out,opts,title,1,root->emitted);
        root->emitted=true;
    }
    else if (opts->writer==INI_WRITER || opts->writer==XML_WRITER) { if (root->emitted) fputc('\n',out); root->emitted=true; }
}
static void array(FILE *out,const struct Options *opts,const char *title,bool open)
{
    if (opts->writer==JSON_WRITER) json_token(out,opts,open ? ARRAY_OPEN : ARRAY_CLOSE,1,false);
    else if (opts->writer==XML_WRITER) xml_element(out,open ? ELEMENT_OPEN : ELEMENT_CLOSE,title,1,true);
}
bool probe_write(FILE *out,const struct Probe *p,const struct Options *opts)
{
    uint8_t videos[sizeof(p->streams)/sizeof(*p->streams)],selected[sizeof(videos)];
    for (size_t i=0;i<p->stream_count;i++) videos[i]=p->streams[i].video;
    if (!vive_probe_select_streams(videos,p->stream_count,selected,p->stream_count,opts->selector_kind,opts->selector_ordinal)) return false;
    struct Object root={.out=out}; document(out,opts,true);
    if (opts->section[PACKET]) {
        top(out,&root,opts,"packets"); array(out,opts,"packets",true);
        size_t index=0;
        for (size_t i=0;i<p->count;i++) if (selected[p->packets[i].stream]) {
            struct Object o=row(out,opts,"packet",opts->entries[PACKET],index++);
            packet(&o,p,p->packets+i,opts); end_row(&o);
        }
        array(out,opts,"packets",false);
    }
    if (opts->section[STREAM] || opts->extra[0] || opts->extra[2]) {
        if (opts->show_entries && opts->section[STREAM]) {
            top(out,&root,opts,"programs"); array(out,opts,"programs",true); array(out,opts,"programs",false);
            top(out,&root,opts,"stream_groups"); array(out,opts,"stream_groups",true); array(out,opts,"stream_groups",false);
        }
        top(out,&root,opts,"streams"); array(out,opts,"streams",true);
        size_t index=0;
        for (size_t i=0;i<p->stream_count;i++) if (selected[i]) {
            struct Object o=row(out,opts,"stream",opts->section[STREAM] ? opts->entries[STREAM] : "",index++);
            stream(&o,p,i,opts); end_row(&o);
        }
        array(out,opts,"streams",false);
    }
    if (opts->section[CHAPTER] || opts->extra[3]) {
        top(out,&root,opts,"chapters"); array(out,opts,"chapters",true);
        char base[32]; snprintf(base,sizeof(base),"1/%" PRIu64,p->chapter_rate);
        for (size_t i=0;i<p->chapter_count;i++) {
            const struct Chapter *c=p->chapters+i;
            struct Object o=row(out,opts,"chapter",opts->section[CHAPTER] ? opts->entries[CHAPTER] : "",i);
            if (name(&o,"id")) { fprintf(o.out,"%" PRId64,(int64_t)c->id); end_field(&o); }
            str(&o,"time_base",base); ticks(&o,"start",c->start); timestamp(&o,"start_time",c->start,1,p->chapter_rate);
            ticks(&o,"end",c->end); timestamp(&o,"end_time",c->end,1,p->chapter_rate);
            if (!opts->show_entries || (opts->section[CHAPTER] && !opts->entries[CHAPTER]) || opts->extra[3])
                tags(&o,&c->tags,opts->tag_entries[2]);
            end_row(&o);
        }
        array(out,opts,"chapters",false);
    }
    if (opts->section[FORMAT] || opts->extra[1]) {
        top(out,&root,opts,"format");
        struct Object o=row(out,opts,"format",opts->section[FORMAT] ? opts->entries[FORMAT] : "",SIZE_MAX);
        format(&o,p,opts); end_row(&o);
    }
    document(out,opts,false);
    return !ferror(out);
}
