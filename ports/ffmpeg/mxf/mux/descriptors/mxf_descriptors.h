/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MXF_DESCRIPTORS_H
#define VIVE_MXF_DESCRIPTORS_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_mxf_desc_tag(uint64_t job, uint64_t size, uint64_t tag);
bool ff_vive_mxf_desc_scalar(uint64_t job, uint64_t size, uint64_t value);
bool ff_vive_mxf_desc_raw(uint64_t job, uint64_t data, uint64_t n);
bool ff_vive_mxf_desc_uid(uint64_t job, uint64_t type, uint64_t ordinal);
bool ff_vive_mxf_desc_key(uint64_t job, uint64_t kind, uint64_t *out);
bool ff_vive_mxf_desc_ber(uint64_t job, uint64_t length);
bool ff_vive_mxf_desc_tell(uint64_t job, uint64_t *pos);
bool ff_vive_mxf_desc_finish(uint64_t job, uint64_t pos);
bool ff_vive_mxf_desc_format(uint64_t job, uint64_t *index, uint64_t *d10, uint64_t *atom, uint64_t *pcm,
                             uint64_t *rate, uint64_t *tn, uint64_t *td);
bool ff_vive_mxf_desc_geometry(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *interlaced,
                               uint64_t *dominance, uint64_t *codec, uint64_t *cid, uint64_t *kind);
bool ff_vive_mxf_desc_pixel(uint64_t job, uint64_t *depth, uint64_t *logw, uint64_t *logh, uint64_t *range, uint64_t *components);
bool ff_vive_mxf_desc_chroma(uint64_t job, uint64_t *value);
bool ff_vive_mxf_desc_color(uint64_t job, uint64_t which, uint64_t *addr);
bool ff_vive_mxf_desc_picture_fields(uint64_t job, uint64_t *standard, uint64_t *n, uint64_t *d, uint64_t *sub);
bool ff_vive_mxf_desc_mastering(uint64_t job, uint64_t *data, uint64_t *p, uint64_t *l);
bool ff_vive_mxf_desc_coordinate(uint64_t data, uint64_t i, uint64_t *n, uint64_t *d);
bool ff_vive_mxf_desc_warn(uint64_t job, uint64_t which);
bool ff_vive_mxf_desc_mpeg(uint64_t job, uint64_t *bits, uint64_t *profile, uint64_t *level, uint64_t *delay,
                           uint64_t *closed, uint64_t *gop, uint64_t *b);
bool ff_vive_mxf_desc_jpeg(uint64_t job, uint64_t *cap, uint64_t *x0, uint64_t *y0, uint64_t *xt,
                           uint64_t *yt, uint64_t *xt0, uint64_t *yt0, uint64_t *components);
bool ff_vive_mxf_desc_ffv(uint64_t job, uint64_t *data, uint64_t *size, uint64_t *version, uint64_t *micro);
bool ff_vive_mxf_desc_sound_fields(uint64_t job, uint64_t *channels, uint64_t *setting, uint64_t *bits, uint64_t *align,
                                   uint64_t *footer, uint64_t *body, uint64_t *unit);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mxf_desc_picture(uint64_t x0);
bool vive_mxf_desc_sound(uint64_t x0, uint64_t x1);
bool vive_mxf_desc_anc(uint64_t x0);
#endif
#endif
