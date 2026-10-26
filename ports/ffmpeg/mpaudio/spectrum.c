/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "spectrum.h"

extern bool vive_mp3_stream_tag(const uint8_t *,size_t,uint64_t,uint64_t,uint8_t *,size_t,uint64_t *);
extern bool vive_mp3_present(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern bool vive_mp3_parser_clock(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                                  uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_mp3_prepare(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,
                             uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_mp3_entropy_rows(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,
    uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);

static uint32_t le32(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1]<<8 | (uint32_t)p[2]<<16 | (uint32_t)p[3]<<24;
}
static uint64_t le64(const uint8_t *p)
{
    return le32(p) | (uint64_t)le32(p+4)<<32;
}

bool mp3_spectrum_next(struct Mp3SpectrumReader *r, struct Mp3Spectrum *frame)
{
    if (r->failed) return false;
    for (;;) {
        const uint8_t *packet;
        size_t bytes;
        uint64_t pos;
        if (!mpa_reader_next(&r->raw,&packet,&bytes,&pos)) break;
        if (!packet) { *frame = (struct Mp3Spectrum){0}; return true; }
        if (!r->identified) {
            uint64_t skip;
            uint8_t tag[48];
            uint64_t remaining = r->file_size >= pos ? r->file_size-pos : 0;
            if (!vive_mp3_stream_tag(packet,bytes,r->seekable,remaining,tag,sizeof tag,&skip)) break;
            r->leading=le32(tag+24);
            r->first_discard=le64(tag+40);
            r->last_discard=(uint64_t)le32(tag+4)*le32(tag+28);
            r->identified=true;
            if (skip) continue;
        }
        unsigned next=r->history_bank^1;
        uint64_t length, kept, missing;
        if (!vive_mp3_prepare(packet,bytes,r->history[r->history_bank],(size_t)r->history_size,
                r->side,sizeof r->side,r->main,sizeof r->main,r->history[next],sizeof r->history[next],
                &length,&kept,&missing)) break;
        struct Mp3Spectrum f={.offset=pos,.bytes=bytes,.sample=r->sample,.pts=r->clock,
            .channels=le32(r->raw.info+16),.rate=le32(r->raw.info+4)};
        uint64_t count=le32(r->raw.info+12),shape,waiting,duration,next_clock;
        if (!vive_mp3_present(r->sample,count,r->leading,r->first_discard,r->last_discard,&f.first_sample,&f.samples) ||
            !vive_mp3_parser_clock(packet,bytes,count,f.rate,r->shape,r->waiting,r->duration,r->clock,
                                   &shape,&waiting,&duration,&next_clock) ||
            !vive_mp3_entropy_rows(packet,bytes,r->main,(size_t)length,r->side,sizeof r->side,
                r->scales[0],sizeof r->scales[0],r->scales[1],sizeof r->scales[1],r->work,sizeof r->work,
                r->staged,sizeof r->staged,r->published,sizeof r->published,missing,&f.rows,&f.concealed)) break;
        r->history_bank=next;
        r->history_size=kept;
        r->sample+=count;
        r->shape=shape;r->waiting=waiting;r->duration=duration;r->clock=next_clock;
        f.coefficients=r->published;
        *frame=f;
        return true;
    }
    r->failed=true;
    return false;
}
