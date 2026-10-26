/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "avi.h"
#include "checked.h"
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#define TAG(a,b,c,d) ((uint32_t)(a)<<24|(uint32_t)(b)<<16|(uint32_t)(c)<<8|(uint32_t)(d))
enum { MASTER_CAP=256 };
struct Buffer { uint8_t *data; size_t len, cap; };
struct Entry { unsigned st; bool key; uint64_t pos, size, duration; };
struct AviWriter {
    FILE *out;
    bool seekable, sparse;
    const struct AviFile *movie;
    uint64_t pos, riff, movi, segment_limit, data_rate, first_frames;
    unsigned segment;
    uint32_t padding;
    struct Buffer header;
    size_t main, odml, stream[AVI_TRACKS], master[AVI_TRACKS];
    uint64_t ticks[AVI_TRACKS], peak[AVI_TRACKS];
    struct Entry *entries;
    size_t count,capacity;
};

static bool add(struct Buffer *b, const void *p, size_t n)
{
    if (n>UINT32_MAX-b->len) return false;
    if (b->len+n>b->cap) {
        size_t cap=b->len+n;
        if (cap<SIZE_MAX/2) cap*=2;
        uint8_t *data=realloc(b->data,cap);
        if (!data) return false;
        b->data=data; b->cap=cap;
    }
    if (n) {
        if (p) memcpy(b->data+b->len,p,n); else memset(b->data+b->len,0,n);
        b->len+=n;
    }
    return true;
}

static bool header(uint8_t b[8], uint32_t tag, uint64_t n)
{
    uint64_t written;
    return vive_avi_write_chunk(b,8,tag,n,&written);
}

static bool start(struct Buffer *b, uint32_t tag, uint64_t n, size_t *at)
{
    uint8_t h[8];
    *at=b->len;
    return header(h,tag,n) && add(b,h,8);
}

static bool end(struct Buffer *b, uint32_t tag, size_t at)
{
    return header(b->data+at,tag,b->len-at-8);
}

static bool block(struct Buffer *b, uint32_t tag, const void *p, size_t n)
{
    size_t at;
    return start(b,tag,n,&at) && add(b,p,n) && add(b,NULL,n&1);
}

static bool list(struct Buffer *b, const char *type, size_t *at)
{
    return start(b,TAG('L','I','S','T'),UINT32_MAX,at) && add(b,type,4);
}

static uint32_t media_tag(unsigned st, unsigned kind)
{
    return ((uint32_t)('0'+st/10)<<24)|((uint32_t)('0'+st%10)<<16)|(kind==AVI_VIDEO ? 0x6463 : 0x7762);
}

static bool send(struct AviWriter *w,const void *p,size_t n)
{
    if (n && fwrite(p,1,n,w->out)!=n) return false;
    w->pos+=n;
    return true;
}

static bool write_tag(struct AviWriter *w,uint32_t tag,uint64_t n)
{
    uint8_t h[8];
    return header(h,tag,n) && send(w,h,8);
}

static bool patch(struct AviWriter *w,uint64_t at,uint32_t tag,uint64_t n)
{
    uint8_t h[8];
    return header(h,tag,n) && !fseeko(w->out,(off_t)at,SEEK_SET) && fwrite(h,1,8,w->out)==8 &&
           !fseeko(w->out,(off_t)w->pos,SEEK_SET);
}

struct AviWriter *avi_writer_new(FILE *out, bool seekable, uint64_t limit, uint32_t padding)
{
    struct AviWriter *w=calloc(1,sizeof *w);
    if (w) {
        struct stat st;
        w->out=out; w->seekable=seekable; w->segment_limit=limit ? limit : 0x40000000; w->padding=padding;
        w->sparse=seekable && fstat(fileno(out),&st)==0 && S_ISREG(st.st_mode) && st.st_size==0;
    }
    return w;
}

bool avi_writer_index(struct AviWriter *w,const struct AviFile *m)
{
    struct Stat { uint64_t bytes, first, last, count; } per[AVI_TRACKS]={0};
    uint64_t total=0, last_pos=0, covered, bits=0;
    for (size_t i=0;i<m->packets;++i) {
        const struct AviPacket *p=&m->packet[i];
        if (!p->indexed || !p->size || p->pos!=p->header+8) continue;
        struct Stat *s=&per[p->stream];
        if (!s->count++) s->first=p->dts;
        s->last=p->dts;
        s->bytes+=p->chunk_size;
        total+=p->chunk_size;
        last_pos=p->header;
    }
    if (!vive_avi_index_coverage(m->file_size,last_pos,total,&covered)) return false;
    if (covered) for (unsigned i=0;i<m->streams;++i) {
        const struct Stat *s=&per[i];
        const struct AviTrack *track=&m->track[i];
        uint64_t rate;
        if (track->kind==AVI_VIDEO && s->count>=2) {
            if (!vive_avi_index_bitrate(s->bytes,s->first,s->last,track->scale,track->rate,&rate)) return false;
            bits+=rate;
            if (bits>INT32_MAX) bits=INT32_MAX;
        }
    }
    w->data_rate=bits/8;
    return true;
}

bool avi_writer_begin(void *ctx, const struct AviFile *m)
{
    struct AviWriter *w=ctx;
    struct Buffer *b=&w->header;
    size_t riff,hdrl,at;
    uint64_t done;
    w->movie=m; w->segment=1;
    for (size_t i=0;i<m->streams;++i) if (m->track[i].kind==AVI_AUDIO) w->data_rate+=m->track[i].hz*m->track[i].unit;
    if (w->data_rate>INT32_MAX/8) w->data_rate=INT32_MAX/8;
    if (!start(b,TAG('R','I','F','F'),UINT32_MAX,&riff) || !add(b,"AVI ",4) || !list(b,"hdrl",&hdrl)) return false;
    w->main=b->len+8;
    if (!block(b,TAG('a','v','i','h'),m->avih.data,56) ||
        !vive_avi_main_values(b->data+w->main,56,w->data_rate,w->seekable,0,&done)) return false;
    for (unsigned i=0;i<m->streams;++i) {
        const struct AviTrack *s=&m->track[i];
        size_t strl;
        if (!list(b,"strl",&strl)) return false;
        w->stream[i]=b->len+8;
        if (!block(b,TAG('s','t','r','h'),s->strh.data,s->strh.size) ||
            !vive_avi_stream_values(b->data+w->stream[i],s->strh.size,s->kind,w->seekable,0,0,&done) ||
            !block(b,TAG('s','t','r','f'),s->strf.data,s->strf.size)) return false;
        if (s->strn.data && !block(b,TAG('s','t','r','n'),s->strn.data,s->strn.size)) return false;
        if (w->seekable) {
            w->master[i]=b->len;
            if (!block(b,TAG('J','U','N','K'),NULL,24+16*MASTER_CAP) ||
                !vive_avi_write_odml(b->data+w->master[i]+8,24,0,0,media_tag(i,s->kind),0,&done)) return false;
        }
        if (s->vprp.data && !block(b,TAG('v','p','r','p'),s->vprp.data,s->vprp.size)) return false;
        if (!end(b,TAG('L','I','S','T'),strl)) return false;
    }
    if (w->seekable) {
        uint8_t odml[260]={'o','d','m','l','d','m','l','h',248};
        w->odml=b->len;
        if (!block(b,TAG('J','U','N','K'),odml,sizeof odml)) return false;
    }
    if (!end(b,TAG('L','I','S','T'),hdrl)) return false;
    if (m->info.data &&
        (!list(b,"INFO",&at) || !add(b,m->info.data,m->info.size) || !end(b,TAG('L','I','S','T'),at))) return false;
    if (!send(w,b->data,b->len)) return false;
    if (w->padding) {
        uint64_t pad=((uint64_t)w->padding+3)&~(uint64_t)3;
        if (!write_tag(w,TAG('J','U','N','K'),pad)) return false;
        if (w->sparse) {
            /* A fresh regular output makes header padding a sparse zero extent. */
            if (fseeko(w->out,(off_t)pad,SEEK_CUR)) return false;
            w->pos+=pad;
        } else {
            static const uint8_t zeros[8192];
            while (pad) {
                size_t n=pad<sizeof zeros ? (size_t)pad : sizeof zeros;
                if (!send(w,zeros,n)) return false;
                pad-=n;
            }
        }
    }
    w->movi=w->pos+8;
    return write_tag(w,TAG('L','I','S','T'),UINT32_MAX) && send(w,"movi",4) && (w->seekable || !fflush(w->out));
}

static bool emit_indexes(struct AviWriter *w)
{
    uint64_t done;
    for (unsigned st=0;st<w->movie->streams;++st) {
        uint64_t n=0,ticks=0,at=w->pos;
        uint32_t tag=media_tag(st,w->movie->track[st].kind);
        for (size_t i=0;i<w->count;++i) if (w->entries[i].st==st) { ++n; ticks+=w->entries[i].duration; }
        uint8_t cell[24];
        uint32_t ix=TAG('i','x','0'+st/10,'0'+st%10);
        if (!write_tag(w,ix,24+8*n) || !vive_avi_write_odml(cell,24,1,n,tag,w->movi,&done) || !send(w,cell,24)) return false;
        for (size_t i=0;i<w->count;++i) {
            const struct Entry *e=&w->entries[i];
            if (e->st==st && (!vive_avi_write_leaf(cell,8,e->pos+8,e->size,e->key,&done) || !send(w,cell,8))) return false;
        }
        uint8_t *master=w->header.data+w->master[st];
        if (w->segment>MASTER_CAP || !header(master,TAG('i','n','d','x'),24+16*MASTER_CAP) ||
            !vive_avi_write_odml(master+8,24,0,w->segment,tag,0,&done) ||
            !vive_avi_write_super(master+32+16*(w->segment-1),16,at,w->pos-at,ticks,&done)) return false;
    }
    return true;
}

static uint64_t video_count(struct AviWriter *w)
{
    uint64_t frames=0;
    for (size_t i=0;i<w->movie->streams;++i)
        if (w->movie->track[i].kind==AVI_VIDEO && w->ticks[i]>frames) frames=w->ticks[i];
    return frames;
}

static bool finish_segment(struct AviWriter *w,bool odml)
{
    if (odml && !emit_indexes(w)) return false;
    if (!patch(w,w->movi-8,TAG('L','I','S','T'),w->pos-w->movi)) return false;
    if (w->segment==1) {
        uint8_t cell[16];
        uint64_t done;
        w->first_frames=video_count(w);
        if (!write_tag(w,TAG('i','d','x','1'),w->count*16)) return false;
        for (size_t i=0;i<w->count;++i) {
            const struct Entry *e=&w->entries[i];
            if (!vive_avi_write_idx1(cell,16,media_tag(e->st,w->movie->track[e->st].kind),e->key,e->pos,e->size,&done)
                || !send(w,cell,16)) return false;
        }
        if (!header(w->header.data,TAG('R','I','F','F'),w->pos-8)) return false;
    }
    w->count=0;
    return patch(w,w->riff,TAG('R','I','F','F'),w->pos-w->riff-8);
}

static bool write_packet(struct AviWriter *w,unsigned st,bool key,const uint8_t *data,size_t n,uint64_t duration)
{
    if (w->seekable && w->pos-w->riff-8>w->segment_limit) {
        if (!finish_segment(w,true)) return false;
        ++w->segment; w->riff=w->pos;
        if (!write_tag(w,TAG('R','I','F','F'),UINT32_MAX) || !send(w,"AVIX",4)) return false;
        w->movi=w->pos+8;
        if (!write_tag(w,TAG('L','I','S','T'),UINT32_MAX) || !send(w,"movi",4)) return false;
    }
    if (w->seekable) {
        if (w->count==w->capacity) {
            size_t cap=w->capacity ? w->capacity*2 : 64;
            if (cap<=w->count || cap>SIZE_MAX/sizeof *w->entries) return false;
            struct Entry *p=realloc(w->entries,cap*sizeof *p);
            if (!p) return false;
            w->entries=p; w->capacity=cap;
        }
        w->entries[w->count++]=(struct Entry){st,key,w->pos-w->movi,n,duration};
    }
    w->ticks[st]+=duration;
    if (n>w->peak[st]) w->peak[st]=n;
    return write_tag(w,media_tag(st,w->movie->track[st].kind),n) && send(w,data,n) &&
           (!(n&1) || send(w,"",1)) && (w->seekable || !fflush(w->out));
}

bool avi_writer_packet(void *ctx,const struct AviFile *m,const struct AviPacket *p,const uint8_t *data)
{
    struct AviWriter *w=ctx;
    if (m->track[p->stream].kind==AVI_VIDEO && w->ticks[p->stream]) {
        while (w->ticks[p->stream]<p->dts)
            if (!write_packet(w,p->stream,false,NULL,0,1)) return false;
    }
    return write_packet(w,p->stream,p->key,data,(size_t)p->size,p->duration);
}

bool avi_writer_end(struct AviWriter *w)
{
    uint64_t done;
    if (!w->movie) return false;
    if (!w->seekable) return !fflush(w->out);
    if (!finish_segment(w,w->segment>1)) return false;
    uint8_t *h=w->header.data;
    if (!vive_avi_main_values(h+w->main,56,w->data_rate,1,w->first_frames,&done)) return false;
    for (size_t i=0;i<w->movie->streams;++i) {
        uint64_t peak=w->peak[i] ? w->peak[i] : w->movie->track[i].kind==AVI_VIDEO ? 0x100000 : 0x3000;
        if (!vive_avi_stream_values(h+w->stream[i],56,w->movie->track[i].kind,1,w->ticks[i],peak,&done)) return false;
    }
    if (w->segment>1) {
        if (!header(h+w->odml,TAG('L','I','S','T'),260)) return false;
        uint64_t frames=video_count(w);
        for (int i=0;i<4;++i) h[w->odml+20+i]=(uint8_t)(frames>>(8*i));
    }
    return !fseeko(w->out,0,SEEK_SET) && fwrite(h,1,w->header.len,w->out)==w->header.len &&
           !fseeko(w->out,(off_t)w->pos,SEEK_SET) && !fflush(w->out);
}

void avi_writer_free(struct AviWriter *w)
{
    if (w) { free(w->header.data); free(w->entries); free(w); }
}
