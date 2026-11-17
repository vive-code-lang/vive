/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <video_hdr/layout.h>
typedef struct FFMovHDRWrite { AVIOContext *io; const AVCodecParameters *par; } FFMovHDRWrite;
bool ff_vive_vhdr_mov_packet(uint64_t job, uint64_t group, uint64_t *raw)
{
    *raw = vhdr_packet(((FFMovHDRWrite *)(uintptr_t)job)->par,group);
    return true;
}
bool ff_vive_vhdr_mov_flags(uint64_t raw, uint64_t *primaries, uint64_t *luminance)
{
    return vhdr_get_flags(raw,primaries,luminance);
}
bool ff_vive_vhdr_mov_light(uint64_t raw, uint64_t *cll, uint64_t *fall) { return vhdr_get_light(raw,cll,fall); }
bool ff_vive_vhdr_mov_getq(uint64_t raw, uint64_t group, uint64_t id, uint64_t *num, uint64_t *den)
{
    return vhdr_getq(raw,group,id,num,den);
}
bool ff_vive_vhdr_mov_scale(uint64_t num, uint64_t den, uint64_t scale, uint64_t *value)
{
    *value = rescale_rational((AVRational){ (int32_t)num, (int32_t)den }, (int)scale);
    return true;
}
bool ff_vive_vhdr_mov_write(uint64_t job, uint64_t width, uint64_t value)
{
    AVIOContext *io = ((FFMovHDRWrite *)(uintptr_t)job)->io;
    if (width == 32) avio_wb32(io,value);
    else avio_wb16(io,value);
    return true;
}
static int vhdr_mov_write(AVIOContext *io, MOVTrack *track, unsigned group)
{
    FFMovHDRWrite job = { io, track->st->codecpar };
    uint64_t size;
    vive_mov_hdr_write((uintptr_t)&job,group,&size);
    return size;
}

#define VHDR_MOV_WRITER(name, group) \
static int mov_write_##name##_tag(AVIOContext *io, MOVTrack *t) \
{ return vhdr_mov_write(io,t,group); }
VHDR_MOV_WRITER(mdcv,VHDR_MASTER)
VHDR_MOV_WRITER(clli,VHDR_LIGHT)
VHDR_MOV_WRITER(amve,VHDR_AMBIENT)
#undef VHDR_MOV_WRITER
