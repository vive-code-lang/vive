/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <video_hdr/layout.h>
typedef struct FFMovHDRRead { AVFormatContext *fc; MOVStreamContext *st; AVIOContext *io; } FFMovHDRRead;
static FFMovHDRRead *vhdr_mr(uint64_t raw) { return (FFMovHDRRead *)(uintptr_t)raw; }

bool ff_vive_vhdr_mov_owned(uint64_t job, uint64_t group, uint64_t *raw)
{
    MOVStreamContext *st = vhdr_mr(job)->st;
    *raw = group == VHDR_MASTER ? (uintptr_t)st->mastering :
           group == VHDR_LIGHT  ? (uintptr_t)st->coll : (uintptr_t)st->ambient;
    return true;
}
bool ff_vive_vhdr_mov_alloc(uint64_t job, uint64_t group, uint64_t *raw)
{
    MOVStreamContext *st = vhdr_mr(job)->st;
    if (group == VHDR_MASTER)
        *raw = (uintptr_t)(st->mastering = av_mastering_display_metadata_alloc_size(&st->mastering_size));
    else if (group == VHDR_LIGHT)
        *raw = (uintptr_t)(st->coll = av_content_light_metadata_alloc(&st->coll_size));
    else
        *raw = (uintptr_t)(st->ambient = av_ambient_viewing_environment_alloc(&st->ambient_size));
    return !!*raw;
}
bool ff_vive_vhdr_mov_read(uint64_t job, uint64_t width, uint64_t *value)
{
    AVIOContext *io = vhdr_mr(job)->io;
    *value = width == 32 ? avio_rb32(io) : width == 16 ? avio_rb16(io) : avio_r8(io);
    return true;
}
bool ff_vive_vhdr_mov_skip(uint64_t job, uint64_t count)
{
    avio_skip(vhdr_mr(job)->io, count);
    return true;
}
bool ff_vive_vhdr_mov_setq(uint64_t raw, uint64_t group, uint64_t id, uint64_t num, uint64_t den)
{
    vhdr_setq(raw,group,id,av_make_q((int32_t)num, den));
    return true;
}
bool ff_vive_vhdr_mov_set_light(uint64_t raw, uint64_t cll, uint64_t fall) { return vhdr_set_light(raw,cll,fall); }
bool ff_vive_vhdr_mov_master_flags(uint64_t raw) { return vhdr_set_flags(raw,1,1); }
bool ff_vive_vhdr_mov_log(uint64_t job, uint64_t op, uint64_t event, uint64_t version)
{
    AVFormatContext *fc = vhdr_mr(job)->fc;
    static const char *const short_box[] = { "Empty Mastering Display Metadata box", "Invalid Mastering Display Color Volume box",
        "Empty Content Light Level box", "Empty Content Light Level Info box", "Empty Ambient Viewing Environment Info box" };
    static const char *const dup[] = { "Mastering Display Metadata", "Mastering Display Color Volume", "COLL", "CLLI/COLL", "AMVE" };
    if (!event)
        av_log(fc, AV_LOG_ERROR, "%s\n", short_box[op]);
    else if (event == 1)
        av_log(fc, AV_LOG_WARNING, "Unsupported %s box version %d\n", op ? "Content Light Level" : "Mastering Display Metadata", (int)version);
    else
        av_log(fc, AV_LOG_WARNING, "Ignoring duplicate %s\n", dup[op]);
    return true;
}
static int vhdr_mov_read(MOVContext *c, AVIOContext *io, MOVAtom atom, unsigned op)
{
    unsigned n = c->fc->nb_streams;
    FFMovHDRRead job = { c->fc, n ? c->fc->streams[n-1]->priv_data : NULL, io };
    uint64_t ret;
    return vive_mov_hdr_read((uintptr_t)&job, op, atom.size, !!n, (uint64_t)(int64_t)AVERROR(ENOMEM), &ret)
           ? (int64_t)ret : AVERROR_INVALIDDATA;
}

#define VHDR_MOV_READER(name, op) \
static int mov_read_##name(MOVContext *c, AVIOContext *pb, MOVAtom atom) \
{ return vhdr_mov_read(c,pb,atom,op); }
VHDR_MOV_READER(smdm,0)
VHDR_MOV_READER(mdcv,1)
VHDR_MOV_READER(coll,2)
VHDR_MOV_READER(clli,3)
VHDR_MOV_READER(amve,4)
#undef VHDR_MOV_READER
