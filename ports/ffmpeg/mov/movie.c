/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "reader.h"
#include "checked.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

bool mov_field(struct MovView v,size_t at,uint32_t *result)
{
    if (at>v.size || v.size-at<4) return false;
    const uint8_t *p=v.data+at;
    *result=(uint32_t)p[0]<<24|(uint32_t)p[1]<<16|(uint32_t)p[2]<<8|p[3];
    return true;
}

bool mov_next(struct MovView v,size_t *cursor,struct MovBox *b)
{
    uint64_t tag,head,n;
    if (*cursor>v.size || !vive_mov_box(v.data+*cursor,v.size-*cursor,v.size-*cursor,&tag,&head,&n)) return false;
    b->tag=(uint32_t)tag;
    b->data=(struct MovView){v.data+*cursor+(size_t)head,(size_t)(n-head)};
    *cursor+=(size_t)n;
    return true;
}

static bool child(struct MovView v,uint32_t tag,struct MovView *value,bool required)
{
    struct MovBox b;
    *value=(struct MovView){0};
    for (size_t i=0;i<v.size;) {
        if (!mov_next(v,&i,&b)) return false;
        if (b.tag==tag) {
            if (value->data) return false;
            *value=b.data;
        }
    }
    return !required || value->data;
}

bool mov_add(struct MovFile *m,struct MovPacket p)
{
    if (m->packets==MOV_MAX_PACKETS) return false;
    if (m->packets==m->capacity) {
        size_t cap=m->capacity ? m->capacity*2 : 64;
        struct MovPacket *v=realloc(m->packet,cap*sizeof *v);
        if (!v) return false;
        m->capacity=cap; m->packet=v;
    }
    m->packet[m->packets++]=p;
    return true;
}

static bool aac_esds(struct MovTrack *t,struct MovView v)
{
    uint64_t tag,at,end;
    if (!vive_mov_descriptor(v.data,v.size,4,v.size,&tag,&at,&end) || tag!=3 || end-at<3) return false;
    uint8_t flags=v.data[at+2];
    at+=3;
    if (flags&0x80) at+=2;
    if (flags&0x40) {
        if (at>=end) return false;
        at+=1+v.data[at];
    }
    if (flags&0x20) at+=2;
    if (!vive_mov_descriptor(v.data,v.size,at,end,&tag,&at,&end) || tag!=4 || end-at<13 ||
        v.data[at]!=0x40 || (v.data[at+1]>>2)!=5) return false;
    at+=13;
    if (!vive_mov_descriptor(v.data,v.size,at,end,&tag,&at,&end) || tag!=5) return false;
    t->config=(struct MovView){v.data+at,(size_t)(end-at)};
    uint64_t rate,channels,index,layout;
    if (!vive_mov_aac_config(t->config.data,t->config.size,&rate,&channels,&index,&layout)) return false;
    t->rate=(unsigned)rate; t->channels=(unsigned)channels; t->rate_index=(unsigned)index;t->layout=(unsigned)layout;
    return true;
}

static bool description(struct MovTrack *t,struct MovView stsd,uint32_t kind)
{
    uint32_t count;
    size_t at=8;
    struct MovBox b;
    if (!mov_field(stsd,4,&count) || count!=1 || !mov_next(stsd,&at,&b) || at!=stsd.size) return false;
    t->entry=(struct MovView){stsd.data+8,stsd.size-8};
    if (kind==MOV_TAG('v','i','d','e') && (b.tag==MOV_TAG('a','v','c','1') || b.tag==MOV_TAG('a','v','c','3'))) {
        uint64_t w,h,n;
        if (b.data.size<78 || !vive_mov_video_desc(b.data.data,b.data.size,&w,&h) ||
            !child((struct MovView){b.data.data+78,b.data.size-78},MOV_TAG('a','v','c','C'),&t->config,true) ||
            !vive_mov_avcc(t->config.data,t->config.size,&n)) return false;
        t->codec=MOV_AVC;t->width=(unsigned)w;t->height=(unsigned)h;t->nal_length=(unsigned)n;
        return true;
    }
    if (kind==MOV_TAG('s','o','u','n') && b.tag==MOV_TAG('m','p','4','a')) {
        struct MovView esds;
        if (b.data.size<28 || b.data.data[8] || b.data.data[9] ||
            !child((struct MovView){b.data.data+28,b.data.size-28},MOV_TAG('e','s','d','s'),&esds,true) || !aac_esds(t,esds)) return false;
        t->codec=MOV_AAC;
        return true;
    }
    return false;
}

static bool track_box(struct MovFile *m,struct MovView trak,struct MovTrack *t)
{
    struct MovView tkhd,mdia,mdhd,hdlr,minf,stbl,stsd,edts;
    uint64_t id,scale,duration;
    uint32_t kind;
    if (!child(trak,MOV_TAG('t','k','h','d'),&tkhd,true) || !vive_mov_track_id(tkhd.data,tkhd.size,&id) ||
        !child(trak,MOV_TAG('m','d','i','a'),&mdia,true) || !child(mdia,MOV_TAG('m','d','h','d'),&mdhd,true) ||
        !vive_mov_media_header(mdhd.data,mdhd.size,&scale,&duration) || !child(mdia,MOV_TAG('h','d','l','r'),&hdlr,true) ||
        !mov_field(hdlr,8,&kind) || !child(mdia,MOV_TAG('m','i','n','f'),&minf,true) ||
        !child(minf,MOV_TAG('s','t','b','l'),&stbl,true) || !child(stbl,MOV_TAG('s','t','s','d'),&stsd,true) ||
        !description(t,stsd,kind)) return false;
    t->id=(unsigned)id;t->scale=(unsigned)scale;t->duration=duration;t->trak=trak;
    for (size_t i=0;i<m->tracks;++i) if (m->track[i].id==id) return false;
    if (!child(trak,MOV_TAG('e','d','t','s'),&edts,false) ||
        (edts.data && !child(edts,MOV_TAG('e','l','s','t'),&t->elst,true))) return false;
    if (!child(stbl,MOV_TAG('s','t','t','s'),&t->stts,true) || !child(stbl,MOV_TAG('c','t','t','s'),&t->ctts,false) ||
        !child(stbl,MOV_TAG('s','t','s','c'),&t->stsc,true) || !child(stbl,MOV_TAG('s','t','s','s'),&t->stss,false) ||
        !child(stbl,MOV_TAG('s','t','s','z'),&t->sizes,false) || !child(stbl,MOV_TAG('s','t','c','o'),&t->offsets,false)) return false;
    if (!t->sizes.data) {
        t->compact=true;
        if (!child(stbl,MOV_TAG('s','t','z','2'),&t->sizes,true)) return false;
    }
    if (!t->offsets.data) {
        t->wide=true;
        if (!child(stbl,MOV_TAG('c','o','6','4'),&t->offsets,true)) return false;
    }
    return true;
}

struct Run { struct MovView v; uint64_t count,i,left,value; };
static bool advance(struct Run *r,uint64_t *out)
{
    if (!r->left) {
        if (r->i>=r->count || !vive_mov_runs(r->v.data,r->v.size,r->i++,&r->left,&r->value)) return false;
    }
    *out=r->value;
    --r->left;
    return true;
}

static bool edits(struct MovFile *m,struct MovTrack *t)
{
    if (!t->elst.data) return true;
    uint32_t count;
    if (!mov_field(t->elst,4,&count) || count>2) return false;
    t->edit_count=count;
    for (uint32_t i=0;i<count;++i) {
        uint64_t d,time;
        if (!vive_mov_edit(t->elst.data,t->elst.size,i,&d,&time) || d>INT64_MAX) return false;
        /* av_rescale_q for nonnegative movie durations, nearest rounding. */
        uint64_t ticks;
        if (!vive_av_rescale_rnd(d,t->scale,m->scale,5,&ticks) || ticks>INT64_MAX) return false;
        if (time==UINT64_MAX) {
            if (i!=0 || count!=2) return false;
            t->empty_ticks=(int64_t)ticks;
        } else {
            if (time>INT64_MAX || (i==0 && count!=1)) return false;
            t->media_start=(int64_t)time; t->edit_duration=ticks;
        }
    }
    return true;
}

static bool audio_edit(struct MovFile *m, struct MovTrack *t, size_t begin)
{
    uint64_t preroll, limit, skip = 0;
    if (!vive_mov_aac_edit_bounds(t->media_start, t->edit_duration, t->scale, &preroll, &limit)) return false;
    size_t used = begin;
    bool presented = false;
    t->audio_seek_offset = -1-t->empty_ticks;
    for (size_t i = begin; i < m->packets; ++i) {
        struct MovPacket p = m->packet[i];
        bool final = i+1 == m->packets;
        uint64_t duration = final ? t->edit_duration : (uint64_t)(m->packet[i+1].dts-p.dts);
        uint64_t keep, discard, leading, last;
        if (!vive_mov_aac_edit_sample((uint64_t)p.pts, duration, t->media_start, limit, preroll, final,
                                      &keep, &discard, &leading, &last)) return false;
        if (!keep) continue;
        p.discard = discard;
        if (!discard && p.pts >= t->media_start && t->audio_seek_offset < 0)
            t->audio_seek_offset = p.pts-t->media_start;
        if (!presented) {
            skip += leading;
            presented = !discard;
        }
        m->packet[used++] = p;
        if (last) break;
    }
    m->packets = used;
    if (used != begin) m->packet[begin].skip_start = skip;
    if (!presented)
        for (size_t i = begin; i < used; ++i)
            m->packet[i].dts = m->packet[i].pts = t->media_start;
    return true;
}

static bool classic(struct MovFile *m,size_t st)
{
    struct MovTrack *t=&m->track[st];
    uint64_t count,fixed,bits,chunks,maps,syncs=0;
    struct Run times={.v=t->stts},comp={.v=t->ctts};
    if (!vive_mov_sizes(t->sizes.data,t->sizes.size,t->compact,&count,&fixed,&bits) || count>MOV_MAX_PACKETS-m->packets ||
        !vive_mov_full_table(t->stts.data,t->stts.size,8,&times.count) ||
        (t->ctts.data && !vive_mov_full_table(t->ctts.data,t->ctts.size,8,&comp.count)) ||
        !vive_mov_full_table(t->stsc.data,t->stsc.size,12,&maps) ||
        !vive_mov_full_table(t->offsets.data,t->offsets.size,t->wide ? 8 : 4,&chunks) ||
        (t->stss.data && !vive_mov_full_table(t->stss.data,t->stss.size,4,&syncs)) || !edits(m,t)) return false;
    if (!count) return !chunks && !maps && !times.count && !comp.count && !syncs;
    uint64_t map=0,first=0,next_chunk=0,per=0,next_per=0,sample=0,sync_index=0,dts=0;
    uint32_t next_sync=0;
    if (!maps || !chunks || !vive_mov_stsc(t->stsc.data,t->stsc.size,0,&first,&per) || first!=1) return false;
    if (maps>1 && !vive_mov_stsc(t->stsc.data,t->stsc.size,1,&next_chunk,&next_per)) return false;
    if (syncs && (!mov_field(t->stss,8,&next_sync) || !next_sync)) return false;
    size_t begin=m->packets;
    for (uint64_t ch=1;ch<=chunks;++ch) {
        uint64_t pos;
        if (ch==next_chunk) {
            ++map; first=next_chunk;per=next_per;next_chunk=0;
            if (map+1<maps && (!vive_mov_stsc(t->stsc.data,t->stsc.size,map+1,&next_chunk,&next_per) || next_chunk<=first)) return false;
        }
        if (!vive_mov_offset(t->offsets.data,t->offsets.size,ch-1,t->wide,&pos)) return false;
        for (uint64_t j=0;j<per;++j,++sample) {
            uint64_t size,delta,off=0;
            if (!vive_mov_sample_size(t->sizes.data,t->sizes.size,sample,count,fixed,bits,&size) ||
                !advance(&times,&delta) || (comp.count && !advance(&comp,&off)) ||
                size>INT32_MAX || pos>INT64_MAX-size || dts>INT64_MAX-delta) return false;
            int64_t ctts=t->ctts.data && t->ctts.data[0]==1 ? (int32_t)off : (int64_t)off;
            if (ctts<0 && -ctts>t->shift) t->shift=-ctts;
            bool key=!t->stss.data || next_sync==sample+1;
            if (next_sync==sample+1 && ++sync_index<syncs &&
                (!mov_field(t->stss,8+4*sync_index,&next_sync) || next_sync<=sample+1)) return false;
            if ((ctts>0 && dts>(uint64_t)(INT64_MAX-ctts)) ||
                !mov_add(m,(struct MovPacket){.stream=st,.position=pos,.size=size,.dts=(int64_t)dts,
                         .pts=(int64_t)dts+ctts,.duration=delta,.key=key})) return false;
            pos+=size;dts+=delta;
        }
    }
    if (sample!=count || map+1!=maps || times.left || times.i!=times.count || comp.left || comp.i!=comp.count || sync_index!=syncs) return false;
    if (t->codec == MOV_AAC && t->edit_count && !audio_edit(m, t, begin)) return false;
    int64_t start=t->empty_ticks-t->media_start;
    for (size_t i=begin;i<m->packets;++i) {
        struct MovPacket *p=&m->packet[i];
        if ((start>0 && (p->dts>INT64_MAX-start || p->pts>INT64_MAX-start)) ||
            (start<0 && p->pts<INT64_MIN-start)) return false;
        p->dts+=start;p->pts+=start;
        if (p->dts<INT64_MIN+t->shift) return false;
        p->dts-=t->shift;
    }
    t->fragment_clock=dts;
    return true;
}

const char *mov_movie(struct MovFile *m)
{
    struct MovView root={m->moov,m->moov_size},mvhd,mvex;
    uint64_t scale,duration;
    if (!child(root,MOV_TAG('m','v','h','d'),&mvhd,true) ||
        !vive_mov_media_header(mvhd.data,mvhd.size,&scale,&duration)) return "invalid mvhd";
    m->scale=(unsigned)scale;
    for (size_t at=0;at<root.size;) {
        struct MovBox b;
        if (!mov_next(root,&at,&b)) return "truncated moov child";
        if (b.tag==MOV_TAG('t','r','a','k')) {
            if (m->tracks==MOV_TRACKS || !track_box(m,b.data,&m->track[m->tracks])) return "invalid or unsupported track";
            ++m->tracks;
        }
    }
    if (!m->tracks || !child(root,MOV_TAG('m','v','e','x'),&mvex,false)) return "invalid track layout";
    if (mvex.data) for (size_t at=0;at<mvex.size;) {
        struct MovBox b;
        if (!mov_next(mvex,&at,&b)) return "invalid mvex";
        if (b.tag==MOV_TAG('t','r','e','x')) {
            uint32_t id,desc,d,n,f;size_t i=0;
            if (b.data.size!=24 || !mov_field(b.data,4,&id) || !mov_field(b.data,8,&desc) || desc!=1 ||
                !mov_field(b.data,12,&d) || !mov_field(b.data,16,&n) || !mov_field(b.data,20,&f)) return "invalid trex";
            while (i<m->tracks && m->track[i].id!=id) ++i;
            if (i==m->tracks) return "trex names absent track";
            m->track[i].default_duration=d;m->track[i].default_size=n;m->track[i].default_flags=f;
        }
    }
    for (size_t i=0;i<m->tracks;++i) if (!classic(m,i)) return "invalid sample table or unsupported edit list";
    return NULL;
}
