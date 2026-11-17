/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <video_hdr/layout.h>
#include "libavutil/intfloat.h"

typedef struct FFMkvHDRRead { AVStream *st; double coords[10]; } FFMkvHDRRead;
static FFMkvHDRRead *vhdr_kr(uint64_t raw) { return (FFMkvHDRRead *)(uintptr_t)raw; }
bool ff_vive_vhdr_mkv_coord(uint64_t job, uint64_t id, uint64_t *bits)
{
    *bits = av_double2int(vhdr_kr(job)->coords[id]);
    return true;
}
bool ff_vive_vhdr_mkv_set_color(uint64_t job, uint64_t id, uint64_t value)
{
    AVCodecParameters *p = vhdr_kr(job)->st->codecpar;
    switch (id) {
    case 0: p->color_space = value; break;
    case 1: p->color_primaries = value; break;
    case 2: p->color_trc = value; break;
    case 3: p->color_range = value; break;
    }
    return true;
}
bool ff_vive_vhdr_mkv_set_location(uint64_t job, uint64_t x, uint64_t y)
{
    vhdr_kr(job)->st->codecpar->chroma_location = av_chroma_location_pos_to_enum(x,y);
    return true;
}
bool ff_vive_vhdr_mkv_alloc(uint64_t group, uint64_t *raw, uint64_t *bytes)
{
    size_t size = 0;
    *raw = group == VHDR_MASTER ? (uintptr_t)av_mastering_display_metadata_alloc_size(&size)
                                : (uintptr_t)av_content_light_metadata_alloc(&size);
    *bytes = size;
    return !!*raw;
}
bool ff_vive_vhdr_mkv_attach(uint64_t job, uint64_t group, uint64_t raw, uint64_t size)
{
    AVCodecParameters *p = vhdr_kr(job)->st->codecpar;
    return !!av_packet_side_data_add(&p->coded_side_data,&p->nb_coded_side_data,vhdr_type(group),
                                     (void *)(uintptr_t)raw, size, 0);
}
bool ff_vive_vhdr_mkv_release(uint64_t raw) { av_free((void *)(uintptr_t)raw); return true; }
bool ff_vive_vhdr_mkv_set_light(uint64_t raw, uint64_t cll, uint64_t fall) { return vhdr_set_light(raw,cll,fall); }
bool ff_vive_vhdr_mkv_setq(uint64_t raw, uint64_t id, uint64_t bits)
{
    vhdr_setq(raw,VHDR_MASTER,id,av_d2q(av_int2double(bits),INT_MAX));
    return true;
}
bool ff_vive_vhdr_mkv_master_flags(uint64_t raw, uint64_t primaries, uint64_t luminance)
{
    return vhdr_set_flags(raw,primaries,luminance);
}
static int mkv_parse_video_color(AVStream *st, const MatroskaTrack *track)
{
    if (!track->video.color.nb_elem) return 0;
    const MatroskaTrackVideoColor *c = track->video.color.elem;
    const MatroskaMasteringMeta *m = &c->mastering_meta;
    FFMkvHDRRead job = { st, { m->r_x,m->r_y,m->g_x,m->g_y,m->b_x,m->b_y,m->white_x,m->white_y,
                               m->max_luminance, m->min_luminance.el.f } };
    uint64_t ret;
    vive_mkv_hdr_read((uintptr_t)&job,c->matrix_coefficients,c->primaries,c->transfer_characteristics,c->range,
                      c->chroma_siting_horz,c->chroma_siting_vert,c->max_cll,c->max_fall,m->min_luminance.count,
                      (uint64_t)(int64_t)AVERROR(ENOMEM),&ret);
    return (int64_t)ret;
}
