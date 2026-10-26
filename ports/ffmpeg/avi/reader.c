/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "avi.h"
#include "checked.h"
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#define TAG(a,b,c,d) ((uint32_t)(a)<<24|(uint32_t)(b)<<16|(uint32_t)(c)<<8|(uint32_t)(d))
enum { ROOT, AVI, HDRL, STRL, MOVI };
struct Ref { uint64_t position, bytes, ticks, tag; };
struct Reader {
    FILE *input;
    bool index_only;
    struct AviFile *movie;
    uint64_t pos, physical, first_packet, movi_base;
    AviBegin *begin;
    AviSink *sink;
    void *ctx;
    struct Ref *super, *leaf;
    size_t ns, nl, cs, cl;
};

static bool grow(void *old, size_t n, size_t *capacity, size_t width, void **result)
{
    if (n<*capacity) { *result=old; return true; }
    size_t c=*capacity ? *capacity*2 : 16;
    if (c<=n || c>SIZE_MAX/width) return false;
    *result=realloc(old,c*width);
    if (!*result) return false;
    *capacity=c;
    return true;
}

static size_t read_bytes(struct Reader *r, void *p, size_t n)
{
    size_t got=fread(p,1,n,r->input);
    r->pos+=got;
    return got;
}

static bool skip(struct Reader *r, uint64_t n)
{
    if (r->physical!=UINT64_MAX) {
        if (r->pos>r->physical || n>r->physical-r->pos || fseeko(r->input,(off_t)n,SEEK_CUR)) return false;
        r->pos+=n;
        return true;
    }
    uint8_t buf[8192];
    while (n) {
        size_t take=n<sizeof buf ? (size_t)n : sizeof buf;
        if (read_bytes(r,buf,take)!=take) return false;
        n-=take;
    }
    return true;
}

static bool blob(struct Reader *r, struct AviBytes *buf, uint64_t n)
{
    if (buf->data || n>SIZE_MAX || (r->physical!=UINT64_MAX && n>r->physical-r->pos)) return false;
    buf->data=malloc(n ? (size_t)n : 1);
    buf->size=(size_t)n;
    return buf->data && read_bytes(r,buf->data,buf->size)==buf->size;
}

static bool info_list(struct Reader *r, uint64_t n)
{
    struct AviBytes *b=&r->movie->info;
    if (!blob(r,b,n)) return false;
    for (uint64_t at=0;at<n;) {
        uint64_t tag,size,span;
        if (!vive_avi_chunk(b->data+at,(size_t)(n-at),n-at,&tag,&size,&span)) return false;
        at+=span;
    }
    return true;
}

static const char *open_movie(struct Reader *r)
{
    struct AviFile *m=r->movie;
    if (m->opened) return NULL;
    if (m->avih.size!=56 || !m->streams) return "missing avih or streams";
    uint32_t declared=(uint32_t)m->avih.data[24]|(uint32_t)m->avih.data[25]<<8|
                      (uint32_t)m->avih.data[26]<<16|(uint32_t)m->avih.data[27]<<24;
    if (declared!=m->streams) return "stream count differs from avih";
    for (size_t i=0;i<m->streams;++i) {
        struct AviTrack *s=&m->track[i];
        if (!vive_avi_track(s->strh.data,s->strh.size,&s->kind,&s->scale,&s->rate,&s->start,&s->unit)) return "invalid strh";
        if (s->kind==AVI_VIDEO) {
            if (!vive_avi_video(s->strf.data,s->strf.size,&s->codec,&s->width,&s->height,&s->extra)) return "unsupported video strf";
        } else if (!vive_avi_pcm(s->strf.data,s->strf.size,s->unit,&s->channels,&s->hz,&s->depth)) return "unsupported audio strf";
        s->clock=s->start;
    }
    m->opened=true;
    return r->begin && !r->begin(r->ctx,m) ? "header sink refused" : NULL;
}

static const char *packet(struct Reader *r, uint32_t tag, uint64_t head, uint64_t size)
{
    struct AviFile *m=r->movie;
    uint64_t st,kind;
    if (!vive_avi_stream_tag(tag,&st,&kind) || st>=m->streams || m->track[st].kind!=kind) return "bad packet stream";
    struct AviTrack *s=&m->track[st];
    uint64_t left=size;
    if (size>INT32_MAX) return "packet exceeds AVPacket size";
    do {
        uint64_t n,ticks,next,key=kind==AVI_AUDIO;
        if (!vive_avi_packet(s->unit,left,s->clock,&n,&ticks,&next)) return "partial PCM frame or invalid packet clock";
        uint64_t pos=r->pos;
        uint8_t *data=NULL;
        if (r->index_only) {
            if (!skip(r,n)) return "indexed packet exceeds file";
        } else {
            data=malloc(n ? (size_t)n : 1);
            if (!data) return "cannot allocate packet";
            if (read_bytes(r,data,(size_t)n)!=n) { free(data); return "truncated movi packet"; }
            m->payload_bytes_read+=n;
            if (kind==AVI_VIDEO && n && !vive_avi_video_packet(data,(size_t)n,s->codec,s->width,s->height,&key)) { free(data); return "invalid video packet"; }
        }
        void *array;
        if (!grow(m->packet,m->packets,&m->packet_capacity,sizeof *m->packet,&array)) { free(data); return "cannot grow packet index"; }
        m->packet=array;
        struct AviPacket *p=&m->packet[m->packets++];
        *p=(struct AviPacket){head,pos,size,n,s->clock,ticks,tag,(unsigned)st,key,false,false};
        bool ok=!n || !r->sink || r->sink(r->ctx,m,p,data);
        free(data);
        if (!ok) return "packet sink refused";
        s->clock=next;
        left-=n;
    } while (left);
    return NULL;
}

static struct AviPacket *find_packet(struct AviFile *m, uint64_t head)
{
    size_t low=0, high=m->packets;
    while (low<high) {
        size_t mid=low+(high-low)/2;
        if (m->packet[mid].header<head) low=mid+1; else high=mid;
    }
    return low<m->packets && m->packet[low].header==head ? &m->packet[low] : NULL;
}

static bool mark(struct AviFile *m, uint64_t head, uint64_t tag, uint64_t n, bool key, uint64_t *ticks)
{
    struct AviPacket *p=find_packet(m,head);
    if (!p || p->tag!=tag || p->chunk_size!=n) return false;
    for (struct AviPacket *end=m->packet+m->packets; p<end && p->header==head; ++p) {
        if (p->indexed && p->index_key!=key) return false;
        p->indexed=true; p->index_key=key;
        if (!m->payload_bytes_read) p->key=key;
        if (ticks) *ticks+=p->duration;
    }
    return true;
}

static bool index1(struct Reader *r, uint64_t size)
{
    uint8_t cell[16];
    uint64_t first_offset=0;
    if (size%16) return false;
    for (uint64_t i=0;i<size;i+=16) {
        uint64_t tag,pos,n,key;
        if (read_bytes(r,cell,16)!=16 || !vive_avi_idx1(cell,16,&tag,&pos,&n,&key)) return false;
        if (!i) {
            uint64_t relative=r->first_packet-r->movi_base;
            if (pos!=r->first_packet && pos!=relative && pos!=relative-4 && pos!=0) return false;
            first_offset=pos;
        }
        if (pos<first_offset || !mark(r->movie,r->first_packet+(pos-first_offset),tag,n,key,NULL)) return false;
    }
    r->movie->idx1+=size/16;
    return true;
}

static bool reference(struct Ref **list, size_t *n, size_t *cap, struct Ref ref)
{
    void *array;
    if (!grow(*list,*n,cap,sizeof **list,&array)) return false;
    *list=array;
    (*list)[(*n)++]=ref;
    return true;
}

static bool odml(struct Reader *r, uint64_t head, uint64_t size, bool master, unsigned expected)
{
    uint8_t cell[24];
    uint64_t kind,n,tag,base,st,stream_kind,ticks=0;
    if (size<24 || read_bytes(r,cell,24)!=24 || !vive_avi_odml(cell,24,size,&kind,&n,&tag,&base) ||
        master!=(kind==0) || !vive_avi_stream_tag(tag,&st,&stream_kind) || st!=expected) return false;
    unsigned width=master ? 16 : 8;
    for (uint64_t i=0;i<n;++i) {
        uint64_t pos,span,duration;
        if (read_bytes(r,cell,width)!=width) return false;
        if (master) {
            if (!vive_avi_super(cell,width,&pos,&span,&duration) ||
                !reference(&r->super,&r->ns,&r->cs,(struct Ref){pos,span,duration,tag})) return false;
        } else if (!vive_avi_leaf(cell,width,base,&pos,&span,&duration) || !mark(r->movie,pos,tag,span,duration,&ticks)) return false;
    }
    if (master) ++r->movie->masters;
    else {
        if (!reference(&r->leaf,&r->nl,&r->cl,(struct Ref){head,size+8,ticks,tag})) return false;
        ++r->movie->leaves;
    }
    return skip(r,size-24-width*n);
}

static const char *walk(struct Reader *r, unsigned scope, uint64_t end, unsigned track, unsigned depth)
{
    if (depth>32) return "excessively nested RIFF lists";
    struct AviFile *m=r->movie;
    while (r->pos<end) {
        uint8_t header[8],name[4];
        uint64_t head=r->pos,tag,n,span;
        size_t got=read_bytes(r,header,8);
        if (!got && end==UINT64_MAX && feof(r->input)) return NULL;
        if (got!=8 || !vive_avi_chunk(header,8,end==UINT64_MAX ? end : end-head,&tag,&n,&span))
            return "truncated or oversized RIFF chunk";
        if (span!=UINT64_MAX && r->physical!=UINT64_MAX && span>r->physical-head) return "chunk exceeds physical file";
        const char *err=NULL;
        if (tag==TAG('R','I','F','F') || tag==TAG('L','I','S','T')) {
            if (n<4 || read_bytes(r,name,4)!=4) return "truncated list type";
            uint64_t stop=span==UINT64_MAX ? UINT64_MAX : head+8+n;
            unsigned child;
            if (scope==ROOT && tag==TAG('R','I','F','F') &&
                !memcmp(name,m->segments ? "AVIX" : "AVI ",4)) {
                ++m->segments; child=AVI;
            } else if (tag!=TAG('L','I','S','T')) return "unexpected RIFF segment";
            else if (scope==AVI && !memcmp(name,"hdrl",4) && !m->opened) child=HDRL;
            else if (scope==HDRL && !memcmp(name,"strl",4) && m->streams<AVI_TRACKS) {
                track=(unsigned)m->streams++; child=STRL;
            } else if (scope==AVI && !memcmp(name,"movi",4)) {
                if ((err=open_movie(r))) return err;
                r->first_packet=0; r->movi_base=head+8; child=MOVI;
            } else if (scope==MOVI && !memcmp(name,"rec ",4)) child=MOVI;
            else if (scope==AVI && !memcmp(name,"INFO",4)) {
                if (!info_list(r,n-4)) return "invalid INFO list";
                child=ROOT;
            } else {
                if (span==UINT64_MAX || !skip(r,n-4)) return "unknown unbounded or truncated list";
                child=ROOT;
            }
            if (child!=ROOT && (err=walk(r,child,stop,track,depth+1))) return err;
        } else if (scope==ROOT) return "expected RIFF AVI/AVIX";
        else if (scope==HDRL && tag==TAG('a','v','i','h')) {
            if (n!=56 || !blob(r,&m->avih,n)) return "invalid avih";
        } else if (scope==STRL && (tag==TAG('s','t','r','h') || tag==TAG('s','t','r','f') ||
                                  tag==TAG('s','t','r','n') || tag==TAG('v','p','r','p'))) {
            struct AviTrack *s=&m->track[track];
            struct AviBytes *b=tag==TAG('s','t','r','h') ? &s->strh : tag==TAG('s','t','r','f') ? &s->strf :
                               tag==TAG('s','t','r','n') ? &s->strn : &s->vprp;
            if (!blob(r,b,n)) return "invalid stream header chunk";
        } else if (scope==STRL && tag==TAG('i','n','d','x')) {
            if (!odml(r,head,n,true,track)) return "invalid OpenDML master index";
        } else if (scope==MOVI && tag>>16==0x6978) {
            uint64_t st,k;
            if (!vive_avi_stream_tag(((tag&0xffff)<<16)|0x6463,&st,&k) || !odml(r,head,n,false,(unsigned)st)) return "invalid OpenDML leaf index";
        } else if (scope==MOVI && (tag>>24)>='0' && (tag>>24)<='9') {
            if (!r->first_packet) r->first_packet=head;
            if ((err=packet(r,(uint32_t)tag,head,n))) return err;
        } else if (scope==AVI && tag==TAG('i','d','x','1')) {
            if (!index1(r,n)) return "idx1 target differs from movi";
        } else if (!skip(r,n)) return "truncated ancillary chunk";
        if (span!=UINT64_MAX && (r->pos!=head+8+n || ((n&1) && !skip(r,1)))) return "invalid RIFF body or missing pad";
    }
    return NULL;
}

static const char *read_movie(FILE *input, struct AviFile *m, AviBegin *begin, AviSink *sink, void *ctx, bool index_only)
{
    struct Reader r={.input=input,.movie=m,.physical=UINT64_MAX,.index_only=index_only,.begin=begin,.sink=sink,.ctx=ctx};
    struct stat stat;
    if (fstat(fileno(input),&stat)==0 && S_ISREG(stat.st_mode)) { r.physical=(uint64_t)stat.st_size; m->file_size=r.physical; m->seekable=true; }
    if (index_only && !m->seekable) return "indexed seeking requires a regular file";
    const char *err=walk(&r,ROOT,UINT64_MAX,0,0);
    if (!err && !m->opened) err="missing movi";
    for (size_t i=0;!err && i<r.ns;++i) {
        struct Ref a=r.super[i];
        size_t j;
        for (j=0;j<r.nl;++j) {
            struct Ref b=r.leaf[j];
            if (a.position==b.position && a.bytes==b.bytes && a.tag==b.tag && a.ticks==b.ticks) break;
        }
        if (j==r.nl) err="OpenDML master target, span or duration differs from leaf";
    }
    if (!err && m->seekable) for (size_t i=0;i<m->packets;++i) {
        const struct AviPacket *p=&m->packet[i];
        if (!p->size || !p->indexed || !p->index_key) continue;
        struct AviTrack *s=&m->track[p->stream];
        void *keys;
        if (!grow(s->keys,s->key_count,&s->key_capacity,sizeof *s->keys,&keys)) {
            err="cannot allocate stream seek index";
            break;
        }
        s->keys=keys; s->keys[s->key_count++]=i;
    }
    free(r.super); free(r.leaf);
    return err;
}

const char *avi_read(FILE *input, struct AviFile *m, AviBegin *begin, AviSink *sink, void *ctx)
{
    return read_movie(input,m,begin,sink,ctx,false);
}

const char *avi_load_index(FILE *input, struct AviFile *m)
{
    return read_movie(input,m,NULL,NULL,NULL,true);
}

const struct AviPacket *avi_seek(FILE *input, const struct AviFile *m, unsigned st, uint64_t timestamp)
{
    if (!m->seekable || st>=m->streams) return NULL;
    const struct AviTrack *s=&m->track[st];
    size_t lo=0,hi=s->key_count;
    while (lo<hi) {
        size_t mid=lo+(hi-lo)/2;
        if (m->packet[s->keys[mid]].dts<=timestamp) lo=mid+1; else hi=mid;
    }
    if (!lo) return NULL;
    const struct AviPacket *found=&m->packet[s->keys[lo-1]];
    return !fseeko(input,(off_t)found->pos,SEEK_SET) ? found : NULL;
}

const struct AviPacket *avi_seek_us(FILE *input, const struct AviFile *m, unsigned st, uint64_t us)
{
    uint64_t ticks;
    if (st>=m->streams || !vive_avi_rescale(us,1,1000000,m->track[st].scale,m->track[st].rate,&ticks)) return NULL;
    return avi_seek(input,m,st,ticks);
}

void avi_clear(struct AviFile *m)
{
    for (size_t i=0;i<m->streams;++i) {
        struct AviTrack *s=&m->track[i];
        free(s->strh.data); free(s->strf.data); free(s->strn.data); free(s->vprp.data); free(s->keys);
    }
    free(m->avih.data); free(m->info.data); free(m->packet);
    *m=(struct AviFile){0};
}
