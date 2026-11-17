/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/bswap.h"
#include <vive_mov_stereo.h>

typedef struct FFMovStereoRead { MOVContext *mov; MOVStreamContext *st; AVIOContext *io; } FFMovStereoRead;
static FFMovStereoRead *most_read(uint64_t raw) { return (FFMovStereoRead *)(uintptr_t)raw; }
static int mov_read_vexu_proj(MOVContext *c, AVIOContext *pb, MOVAtom atom);

bool ff_vive_most_u32(uint64_t raw, uint64_t *v)  { *v = avio_rb32(most_read(raw)->io); return true; }
bool ff_vive_most_tag(uint64_t raw, uint64_t *v)  { *v = av_bswap32(avio_rl32(most_read(raw)->io)); return true; }
bool ff_vive_most_byte(uint64_t raw, uint64_t *v) { *v = avio_r8(most_read(raw)->io); return true; }
bool ff_vive_most_skip(uint64_t raw, uint64_t n)  { avio_skip(most_read(raw)->io, n); return true; }
bool ff_vive_most_have(uint64_t raw, uint64_t *v) { *v = !!most_read(raw)->st->stereo3d; return true; }
bool ff_vive_most_new(uint64_t raw)
{
    MOVStreamContext *st = most_read(raw)->st;
    st->stereo3d = av_stereo3d_alloc_size(&st->stereo3d_size);
    return !!st->stereo3d;
}
bool ff_vive_most_layout(uint64_t raw, uint64_t type)
{
    most_read(raw)->st->stereo3d->type = type;
    return true;
}
bool ff_vive_most_fov(uint64_t raw, uint64_t value)
{
    most_read(raw)->st->stereo3d->horizontal_field_of_view = (AVRational){ (int32_t)value, 1000 };
    return true;
}
bool ff_vive_most_eyes(uint64_t raw, uint64_t flags, uint64_t type, uint64_t view, uint64_t eye,
                       uint64_t baseline, uint64_t num, uint64_t den)
{
    AVStereo3D *st = most_read(raw)->st->stereo3d;
    st->flags = flags; st->type = type; st->view = view; st->primary_eye = eye;
    st->baseline = baseline;
    st->horizontal_disparity_adjustment = (AVRational){ (int32_t)num, (int)den };
    return true;
}
bool ff_vive_most_proj(uint64_t raw, uint64_t size, uint64_t *status)
{
    FFMovStereoRead *j = most_read(raw);
    *status = (int64_t)mov_read_vexu_proj(j->mov, j->io, (MOVAtom){ MKTAG('p','r','o','j'), size });
    return true;
}
bool ff_vive_most_read_log(uint64_t raw, uint64_t event, uint64_t scope, uint64_t value)
{
    AVFormatContext *fc = most_read(raw)->mov->fc;
    uint32_t parent = av_bswap32(scope), name = av_bswap32(value);
    switch (event) {
    case 0: av_log(fc, AV_LOG_ERROR, "Invalid child size in %s box\n", av_fourcc2str(parent)); break;
    case 1: av_log(fc, AV_LOG_ERROR, "Invalid size of %s box: %d\n", av_fourcc2str(parent), (int)value); break;
    case 2: av_log(fc, AV_LOG_WARNING, "Unknown tag in %s: %s\n", av_fourcc2str(parent), av_fourcc2str(name)); break;
    case 3: av_log(fc, AV_LOG_ERROR, "Empty stereoscopic video box\n"); break;
    case 4: av_log(fc, AV_LOG_WARNING, "Unknown st3d mode value %d\n", (int)value); break;
    case 5: av_log(fc, AV_LOG_ERROR, "Expected %s box, got %s\n", av_fourcc2str(parent), av_fourcc2str(name)); break;
    case 6: av_log(fc, AV_LOG_WARNING, "Unknown hero eye type: %d\n", (int)value); break;
    case 7: av_log(fc, AV_LOG_ERROR, "Invalid size of hfov box: %"PRIu64"\n", value); break;
    case 8: av_log(fc, AV_LOG_ERROR, "Empty video extension usage box\n"); break;
    }
    return true;
}
static int most_read_atom(MOVContext *c, AVIOContext *io, MOVAtom atom, unsigned op)
{
    uint64_t status;
    if (!c->fc->nb_streams)
        return 0;
    FFMovStereoRead j = { c, c->fc->streams[c->fc->nb_streams - 1]->priv_data, io };
    return vive_mov_stereo_read((uintptr_t)&j, op, atom.size, (uint64_t)(int64_t)AVERROR(ENOMEM), &status)
             ? (int64_t)status : AVERROR_INVALIDDATA;
}
