/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "stream.h"
#include "../media.h"
#include <stdlib.h>
#include <string.h>

typedef uint64_t W;
bool vive_ogg_page_step(const uint8_t *,size_t,W,W,W *,W *,W *,W *,W *,W *,W *,W *,W *,W *,W *);
bool vive_ogg_register(const uint8_t *,size_t,uint8_t *,size_t,W,W,W,W,W,
                       W *,W *,W *,W *,W *,W *,W *,W *);
bool vive_ogg_piece(const uint8_t *,size_t,W,W,W,W,W *,W *,W *,W *);
bool vive_ogg_stream_page(W,W,W,W,W,W,W *,W *,W *);
bool vive_ogg_flac_select(const uint8_t *,size_t,W,W,W,W,W,W *,W *,W *);
bool vive_ogg_flac_chain(const uint8_t *,size_t,uint8_t *,size_t,W,W,W,W,W,W,W,W *,W *,W *,W *);
bool vive_ogg_flac_packet(const uint8_t *,size_t,uint8_t *,size_t,W,W,W,W *,W *,W *,W *,W *);
bool vive_ogg_flac_finish(const uint8_t *,size_t,W,W,W,W *);
bool vive_ogg_flac_shape(const uint8_t *,size_t,W *,W *,W *,W *,W *);
bool vive_ogg_mux_page(const uint8_t *,size_t,uint8_t *,size_t,W,W,W,W,W,W,W *,W *,W *,W *);
bool vive_ogg_flac_write_ident(const uint8_t *,size_t,uint8_t *,size_t,W *);
bool vive_ogg_flac_comment(const uint8_t *,size_t,uint8_t *,size_t,W,W *);
bool vive_ogg_flac_comment_mode(const uint8_t *,size_t,uint8_t *,size_t,W,W,W *);
bool vive_ogg_flac_comment_plan(const uint8_t *,size_t,W,W *,W *,W *,W *,W *);
bool vive_ogg_flac_range(const uint8_t *,size_t,W,W,W,W,W,W *,W *,W *);
bool vive_ogg_flac_pcm_footer(uint8_t *,size_t,W,W *);
bool vive_ogg_flac_earlier(W,W,W,W,W *);
bool vive_ogg_stream_serial(W,W,W *);
bool vive_ogg_flac_native_metadata(const uint8_t *,size_t,W,W *,W *,W *);
bool vive_ogg_batch_init(uint8_t *,size_t,W *);
bool vive_ogg_batch_add(const uint8_t *,size_t,uint8_t *,size_t,W,W,W,W,W,W *,W *,W *);
bool vive_ogg_batch_seal(uint8_t *,size_t,uint8_t *,size_t,W,W,W,W *,W *,W *);
bool vive_flac_stream_start(const uint8_t *,size_t,W *,W *,W *,W *,W *,W *,W *);
bool vive_flac_stream_packet(const uint8_t *,size_t,uint8_t *,size_t,W,W,W,W,W *,W *);

enum { PAGE_BYTES=27+255+255*255, BATCH_BYTES=40+255+255*255, TRACK_BYTES=64, FLAC_CURSOR=128 };
struct Buffer { uint8_t *p; size_t len, capacity; };
struct Page {
    uint8_t buf[PAGE_BYTES];
    size_t n, consumed;
    W serial, sequence, flags, granule, count, last, body, scanned;
};

static bool reserve(struct Buffer *b, size_t need) {
    if (need <= b->capacity) return true;
    size_t cap = b->capacity && b->capacity <= SIZE_MAX/2 ? b->capacity*2 : need;
    if (cap < need) cap=need;
    uint8_t *p=realloc(b->p,cap);
    if (!p) return false;
    b->p=p; b->capacity=cap;
    return true;
}

static void discard(struct Page *p, size_t n) {
    p->n-=n;
    if (p->n) memmove(p->buf,p->buf+n,p->n);
}

enum { PAGE_INPUT_ERROR=-1, PAGE_INVALID=-2 };

/* Request the exact prefix needed by the checked scanner. Keep bytes read
   during resynchronization, including a possible capture inside a bad page. */
static int read_page(FILE *in, struct Page *p, bool strict) {
    discard(p,p->consumed); p->consumed=0;
    for (;;) {
        W skip,need,size;
        if (!vive_ogg_page_step(p->buf,p->n,strict,p->scanned,&skip,&need,&size,&p->serial,&p->sequence,
                                &p->flags,&p->granule,&p->count,&p->last,&p->body,&p->scanned)) return PAGE_INVALID;
        if (skip) {
            discard(p,(size_t)skip);
            continue;
        }
        if (size) {
            p->consumed=(size_t)size;
            return 1;
        }
        size_t want=(size_t)need-p->n;
        size_t n=fread(p->buf+p->n,1,want,in);
        p->n+=n;
        if (!n) return ferror(in) ? PAGE_INPUT_ERROR : strict && p->n ? PAGE_INVALID : 0;
    }
}

struct Decode {
    uint8_t track[TRACK_BYTES];
    struct Buffer packet, pcm;
    W selected, ordinal, expected, eos, group, started, base;
    OggPcm output_pcm;
};

static bool emit_packet(struct Decode *d, FILE *out, enum OggFlacOutput format,
                        bool strict, W stamp, OggFrame observe, void *opaque) {
    W kind,start,size,pts,duration;
    if (!vive_ogg_flac_packet(d->packet.p,d->packet.len,d->track,sizeof d->track,
                              strict,stamp,d->base,&kind,&start,&size,&pts,&duration)) return false;
    if (kind && observe && !observe(opaque,(uint32_t)d->selected,pts,duration,stamp,
                                    d->packet.p,d->packet.len)) return false;
    if (!out && !d->output_pcm) return true;
    if (format==OGG_NATIVE_FLAC)
        return fwrite(d->packet.p+start,1,(size_t)size,out)==size && !fflush(out);
    if (!kind) return true;
    W ch,rate,bits,bound,capacity,used,consumed,changed;
    return vive_ogg_flac_shape(d->track,sizeof d->track,&ch,&rate,&bits,&bound,&capacity) &&
           reserve(&d->pcm,(size_t)capacity) &&
           vive_ogg_flac_pcm_footer(d->packet.p,d->packet.len,strict,&changed) &&
           vive_flac_frame(d->packet.p,d->packet.len,d->pcm.p,d->pcm.capacity,ch,rate,bits,bound,
                           &used,&consumed) && consumed==d->packet.len &&
           (d->output_pcm ? d->output_pcm(opaque,d->pcm.p,(size_t)used)
                          : fwrite(d->pcm.p,1,(size_t)used,out)==used && !fflush(out));
}

static bool consume(struct Decode *d, struct Page *p, FILE *out, W wanted, bool strict,
                    enum OggFlacOutput format, OggFrame observe, void *opaque) {
    W take,skip,eos,action;
    if (!vive_ogg_flac_chain(p->buf,p->consumed,d->track,sizeof d->track,strict,d->selected,p->serial,
                             p->flags,d->group,d->started,d->base,&d->group,&d->started,&d->base,&action))
        return false;
    if (action==2) return true;
    if (action==1) {
        d->selected=p->serial; d->eos=0; d->expected=UINT64_MAX; d->packet.len=0;
    }
    if (!vive_ogg_flac_select(p->buf,p->consumed,p->serial,p->flags,d->ordinal,wanted,d->selected,
                              &take,&d->ordinal,&d->selected)) return false;
    if (!take) return true;
    if (!vive_ogg_stream_page(strict,d->expected,d->packet.len,d->eos,p->flags,p->sequence,
                              &d->expected,&skip,&eos)) return false;
    W idx=0,pos=p->body;
    while (idx<p->count) {
        W len,complete,stamp;
        if (!vive_ogg_piece(p->buf,p->consumed,idx,pos,p->last,p->granule,&idx,&len,&complete,&stamp))
            return false;
        if (!skip) {
            if (len>SIZE_MAX-d->packet.len || !reserve(&d->packet,d->packet.len+(size_t)len)) return false;
            if (len) memcpy(d->packet.p+d->packet.len,p->buf+pos,(size_t)len);
            d->packet.len+=(size_t)len;
            if (complete) {
                if (!emit_packet(d,out,format,strict,stamp,observe,opaque)) return false;
                d->packet.len=0;
            }
        } else if (complete) skip=0;
        pos+=len;
    }
    if (eos) {
        d->eos=1;
        W samples;
        if (strict && !vive_ogg_flac_finish(d->track,sizeof d->track,strict,d->packet.len,d->eos,&samples))
            return false;
    }
    return true;
}

static bool read_rest(FILE *in,struct Page *p,struct Decode *d,int status,FILE *out,
                      W track,bool strict,enum OggFlacOutput format,OggFrame observe,void *opaque) {
    while (status==1) {
        if (!consume(d,p,out,track,strict,format,observe,opaque)) return false;
        status=read_page(in,p,strict);
    }
    W samples;
    /* Like ffmpeg without -xerror, a demux error after emitted audio can
       retire a valid prefix. Host I/O errors remain failures. */
    bool terminal=status==0 || (!strict && status==PAGE_INVALID);
    return terminal && vive_ogg_flac_finish(d->track,sizeof d->track,strict,d->packet.len,d->eos,&samples);
}

bool ogg_flac_demux(FILE *in,FILE *out,W track,bool strict,enum OggFlacOutput format,
                    OggFrame observe,void *opaque) {
    struct Page p={0};
    struct Decode d={.selected=UINT64_MAX,.expected=UINT64_MAX};
    bool ok=read_rest(in,&p,&d,read_page(in,&p,strict),out,track,strict,format,observe,opaque);
    free(d.packet.p); free(d.pcm.p);
    return ok;
}

struct OggReader {
    FILE *input;
    struct Page selected_page, next_page;
    struct Decode decoder;
    int pending;
    bool strict, read;
};

void ogg_flac_close(struct OggReader *r) {
    if (!r) return;
    free(r->decoder.packet.p);
    free(r->decoder.pcm.p);
    free(r);
}

enum OggAdmission ogg_flac_open(FILE *in,enum OggMap mode,W index,bool strict,
                                struct OggReader **reader,struct OggSelected *selected) {
    struct OggReader *r=calloc(1,sizeof *r);
    if (!r) return OGG_INVALID_INPUT;
    struct Buffer table={0};
    struct OggSelected found={0};
    W rows=0,score=0,kind=UINT64_MAX;
    enum OggAdmission status=OGG_INVALID_INPUT;
    struct Page *p=&r->next_page;
    r->input=in; r->strict=strict;
    while ((r->pending=read_page(in,p,strict))==1 && (p->flags&2)) {
        W next,take,new_kind,audio,ch,hz,bits;
        if (rows>=SIZE_MAX/16 || !reserve(&table,(size_t)(rows+1)*16) ||
            !vive_ogg_register(p->buf,p->consumed,table.p,table.capacity,rows,p->serial,mode,index,score,
                               &next,&take,&score,&new_kind,&audio,&ch,&hz,&bits)) goto done;
        if (take) {
            kind=new_kind;
            found=(struct OggSelected){rows,audio,p->serial,ch,hz,bits};
            if (kind==1) r->selected_page=*p;
        }
        rows=next;
    }
    if (r->pending<0) goto done;
    if (kind==UINT64_MAX) { status=OGG_MISSING_STREAM; goto done; }
    if (kind!=1) { status=OGG_UNSUPPORTED_STREAM; goto done; }
    /* The shared reader replays the selected BOS, bringing group to rows.
       The other serials will be ignored without buffering their payloads. */
    r->decoder.selected=found.serial;
    r->decoder.expected=UINT64_MAX;
    r->decoder.group=rows-1;
    *reader=r;
    *selected=found;
    status=OGG_ADMITTED;
done:
    free(table.p);
    if (status!=OGG_ADMITTED) ogg_flac_close(r);
    return status;
}

bool ogg_flac_read(struct OggReader *r,FILE *out,enum OggFlacOutput format,OggFrame observe,
                   OggPcm samples,void *opaque) {
    if (r->read) return false;
    r->read=true;
    r->decoder.output_pcm=samples;
    return consume(&r->decoder,&r->selected_page,out,0,r->strict,format,observe,opaque) &&
           read_rest(r->input,&r->next_page,&r->decoder,r->pending,out,0,r->strict,format,observe,opaque);
}

static bool write_packet(FILE *out,const uint8_t *data,size_t n,W serial,W *seq,
                         bool bos,bool eos,W granule) {
    uint8_t page[PAGE_BYTES];
    W pos=0,done,written;
    do {
        if (!vive_ogg_mux_page(data,n,page,sizeof page,pos,serial,*seq,bos,eos,granule,
                               &pos,&done,seq,&written) ||
            fwrite(page,1,(size_t)written,out)!=written || fflush(out)) return false;
    } while (!done);
    return true;
}

static bool read_bytes(FILE *in,struct Buffer *b,size_t n) {
    if (!reserve(b,n)) return false;
    size_t need=n-b->len;
    if (need && fread(b->p+b->len,1,need,in)!=need) return false;
    b->len=n;
    return true;
}

static bool skip_bytes(FILE *in,W n) {
    uint8_t buf[4096];
    while (n) {
        size_t step=n<sizeof buf?(size_t)n:sizeof buf;
        if (fread(buf,1,step,in)!=step) return false;
        n-=step;
    }
    return true;
}

/* Each active stream retains one encoded frame. The checked comparison of
   sample endpoints keeps different sample rates in a single physical order. */
struct MuxTrack {
    FILE *in;
    W serial, seq, ch, rate, bits, block, declared, last, end;
    struct Buffer packet, comment;
    uint8_t batch[BATCH_BYTES], page[PAGE_BYTES];
    W pos, page_bytes, granule;
    int first;
    bool ready;
};

static bool mux_ident(struct MuxTrack *t,FILE *out) {
    uint8_t header[42],ident[51];
    W mask,written;
    return fread(header,1,sizeof header,t->in)==sizeof header &&
           vive_flac_stream_start(header,sizeof header,&t->ch,&t->rate,&t->bits,&t->block,
                                  &t->declared,&mask,&t->last) &&
           vive_ogg_flac_write_ident(header,sizeof header,ident,sizeof ident,&written) &&
           write_packet(out,ident,(size_t)written,t->serial,&t->seq,true,false,0);
}

static bool mux_metadata(struct MuxTrack *t,FILE *out,bool exact) {
    uint8_t prefix[4],empty[50];
    W written;
    while (!t->last) {
        W len,keep;
        if (fread(prefix,1,4,t->in)!=4 ||
            !vive_ogg_flac_native_metadata(prefix,4,t->comment.len,&len,&t->last,&keep)) return false;
        if (!keep) {
            if (!skip_bytes(t->in,len)) return false;
        } else {
            W first,entries,layout,kept,size;
            if (!reserve(&t->packet,(size_t)len+4)) return false;
            memcpy(t->packet.p,prefix,4); t->packet.len=4;
            if (!read_bytes(t->in,&t->packet,(size_t)len+4) ||
                !vive_ogg_flac_comment_plan(t->packet.p,t->packet.len,t->ch,&first,&entries,&layout,&kept,&size) ||
                !reserve(&t->comment,(size_t)size+(exact ? 0 : 32)) ||
                !vive_ogg_flac_comment_mode(t->packet.p,t->packet.len,t->comment.p,t->comment.capacity,t->ch,exact,&written))
                return false;
            t->comment.len=(size_t)written;
        }
    }
    t->first=fgetc(t->in);
    if (ferror(t->in) ||
        (!t->comment.len && !vive_ogg_flac_comment_mode(NULL,0,empty,sizeof empty,t->ch,exact,&written)))
        return false;
    return write_packet(out,t->comment.len?t->comment.p:empty,t->comment.len?t->comment.len:(size_t)written,
                        t->serial,&t->seq,false,false,0);
}

static bool mux_next(struct MuxTrack *t) {
    uint8_t cursor[FLAC_CURSOR]={0};
    W used,needed,pts,duration;
    t->ready=false;
    if (t->first==EOF) return !t->declared || t->end==t->declared;
    if (!reserve(&t->packet,1)) return false;
    t->packet.p[0]=(uint8_t)t->first; t->packet.len=1;
    for (;;) {
        if (!vive_flac_stream_packet(t->packet.p,t->packet.len,cursor,sizeof cursor,t->ch,t->rate,
                                     t->bits,t->block,&used,&needed)) return false;
        if (used) break;
        if (needed<=t->packet.len || needed>SIZE_MAX || !read_bytes(t->in,&t->packet,(size_t)needed))
            return false;
    }
    if (used!=t->packet.len || !vive_ogg_flac_range(t->packet.p,t->packet.len,t->ch,t->rate,
                                                    t->bits,t->block,0,&pts,&duration,&t->end)) return false;
    t->first=fgetc(t->in);
    t->ready=true;
    return !ferror(t->in);
}

static bool mux_page(struct MuxTrack *t,W span) {
    t->page_bytes=0;
    for (;;) {
        if (!t->ready && !mux_next(t)) return false;
        if (!t->ready) return true;
        W complete,flush;
        bool eof=t->first==EOF;
        if (!vive_ogg_batch_add(t->packet.p,t->packet.len,t->batch,sizeof t->batch,t->pos,t->end,
                                t->rate,span,eof,&t->pos,&complete,&flush)) return false;
        if (complete) { t->ready=false; t->pos=0; }
        if (flush)
            return vive_ogg_batch_seal(t->batch,sizeof t->batch,t->page,sizeof t->page,t->serial,t->seq,
                                       eof && complete,&t->seq,&t->page_bytes,&t->granule);
    }
}

bool ogg_flac_mux_command(FILE *const inputs[],size_t count,FILE *out,uint32_t first_serial,W span,bool exact) {
    W last;
    if (!count || !vive_ogg_stream_serial(exact ? first_serial : 0,count-1,&last)) return false;
    struct MuxTrack *tracks=calloc(count,sizeof *tracks);
    if (!tracks) return false;
    bool ok=false;
    FILE *random=exact ? NULL : fopen("/dev/urandom","rb");
    if (!exact && !random) goto done;
    for (size_t i=0;i<count;i++) {
        tracks[i].in=inputs[i];
        W capacity;
        if (!vive_ogg_batch_init(tracks[i].batch,sizeof tracks[i].batch,&capacity)) goto done;
        if (exact) {
            if (!vive_ogg_stream_serial(first_serial,i,&tracks[i].serial)) goto done;
        } else {
            size_t j;
            do {
                uint32_t serial;
                if (fread(&serial,sizeof serial,1,random)!=1) goto done;
                tracks[i].serial=serial;
                for (j=0;j<i && tracks[j].serial!=serial;j++) {}
            } while (j<i);
        }
        if (!mux_ident(&tracks[i],out)) goto done;
    }
    for (size_t i=0;i<count;i++)
        if (!mux_metadata(&tracks[i],out,exact)) goto done;
    for (size_t i=0;i<count;i++)
        if (!mux_page(&tracks[i],span)) goto done;
    for (;;) {
        struct MuxTrack *next=NULL;
        for (size_t i=0;i<count;i++) {
            struct MuxTrack *t=&tracks[i];
            if (!t->page_bytes) continue;
            W earlier;
            if (next && !vive_ogg_flac_earlier(t->granule,t->rate,next->granule,next->rate,&earlier)) goto done;
            if (!next || earlier) next=t;
        }
        if (!next) { ok=true; break; }
        if (fwrite(next->page,1,(size_t)next->page_bytes,out)!=next->page_bytes ||
            fflush(out) || !mux_page(next,span)) break;
    }
done:
    if (random) fclose(random);
    for (size_t i=0;i<count;i++) {
        free(tracks[i].packet.p);
        free(tracks[i].comment.p);
    }
    free(tracks);
    return ok;
}

bool ogg_flac_mux_duration(FILE *const inputs[],size_t count,FILE *out,uint32_t first_serial,W span) {
    return ogg_flac_mux_command(inputs,count,out,first_serial,span,true);
}

bool ogg_flac_mux_many(FILE *const inputs[],size_t count,FILE *out,uint32_t serial) {
    return ogg_flac_mux_duration(inputs,count,out,serial,1000000);
}

bool ogg_flac_mux(FILE *in,FILE *out,uint32_t serial) {
    return ogg_flac_mux_many(&in,1,out,serial);
}
