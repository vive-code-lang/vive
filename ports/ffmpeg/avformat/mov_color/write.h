/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mov_color.h>

typedef struct FFColrWrite { AVIOContext *io; MOVTrack *track; AVFormatContext *format; } FFColrWrite;
static FFColrWrite *colr_write(uint64_t raw) { return (FFColrWrite *)(uintptr_t)raw; }
static unsigned colr_mode(const MOVTrack *t)
{
    return t->mode == MODE_MOV ? 1 : t->mode == MODE_MP4 || t->mode == MODE_AVIF ? 2 : 0;
}
bool ff_vive_colr_profile(uint64_t raw, uint64_t *entry, uint64_t *size)
{
    AVCodecParameters *par = colr_write(raw)->track->st->codecpar;
    const AVPacketSideData *sd = av_packet_side_data_get(par->coded_side_data, par->nb_coded_side_data,
                                                         AV_PKT_DATA_ICC_PROFILE);
    *entry = (uintptr_t)sd;
    *size = sd ? sd->size : 0;
    return true;
}
bool ff_vive_colr_emit_profile(uint64_t raw, uint64_t entry)
{
    const AVPacketSideData *sd = (const void *)(uintptr_t)entry;
    avio_write(colr_write(raw)->io, sd->data, sd->size);
    return true;
}
bool ff_vive_colr_put(uint64_t raw, uint64_t width, uint64_t value)
{
    AVIOContext *io = colr_write(raw)->io;
    if (width == 32) avio_wb32(io, value);
    else if (width == 16) avio_wb16(io, value);
    else avio_w8(io, value);
    return true;
}
bool ff_vive_colr_tell(uint64_t raw, uint64_t *pos)
{
    *pos = avio_tell(colr_write(raw)->io);
    return true;
}
bool ff_vive_colr_close(uint64_t raw, uint64_t pos, uint64_t *size)
{
    *size = update_size(colr_write(raw)->io, pos);
    return true;
}
bool ff_vive_colr_write_log(uint64_t raw, uint64_t inactive)
{
    if (inactive)
        av_log(colr_write(raw)->format, AV_LOG_WARNING, "Not writing 'colr' atom. Format is not MOV or MP4 or AVIF.\n");
    else
        av_log(NULL, AV_LOG_INFO, "no ICC profile found, will write nclx/nclc colour info instead\n");
    return true;
}
bool ff_vive_colr_valid_mode(uint64_t raw)
{
    av_assert0(colr_mode(colr_write(raw)->track));
    return true;
}
static int mov_write_colr_tag(AVIOContext *io, MOVTrack *track, int prefer)
{
    FFColrWrite job = { io, track, NULL };
    const AVCodecParameters *p = track->par;
    uint64_t size;
    vive_mov_color_write((uintptr_t)&job, colr_mode(track), !!prefer, (unsigned)p->color_primaries,
                         (unsigned)p->color_trc, (unsigned)p->color_space, (unsigned)p->color_range, &size);
    return size;
}
static void colr_write_track(MOVMuxContext *mov, AVIOContext *io, MOVTrack *track)
{
    FFColrWrite job = { io, track, mov->fc };
    const AVCodecParameters *p = track->par;
    uint64_t emit, prefer;
    vive_mov_color_select((uintptr_t)&job, colr_mode(track), !!(mov->flags & FF_MOV_FLAG_WRITE_COLR),
                          !!(mov->flags & FF_MOV_FLAG_PREFER_ICC), (unsigned)p->color_primaries,
                          (unsigned)p->color_trc, (unsigned)p->color_space, &emit, &prefer);
    if (emit)
        mov_write_colr_tag(io, track, prefer);
}
