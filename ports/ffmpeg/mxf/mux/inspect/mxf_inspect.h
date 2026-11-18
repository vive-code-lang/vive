/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MXF_INSPECT_H
#define VIVE_MXF_INSPECT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_mxfi_aspect(uint64_t job,uint64_t num,uint64_t den,uint64_t limit);
bool ff_vive_mxfi_geometry(uint64_t job,uint64_t *width,uint64_t *height);
bool ff_vive_mxfi_mpeg_state(uint64_t job,uint64_t *profile,uint64_t *level,uint64_t *closed,uint64_t *sequence);
bool ff_vive_mxfi_mpeg_sequence(uint64_t job,uint64_t profile,uint64_t level,uint64_t delay);
bool ff_vive_mxfi_mpeg_picture(uint64_t job,uint64_t fields,uint64_t dominance);
bool ff_vive_mxfi_mpeg_gop(uint64_t job,uint64_t sequence,uint64_t closed);
bool ff_vive_mxfi_mpeg_ordering(uint64_t job);
bool ff_vive_mxfi_fields(uint64_t job,uint64_t fields);
bool ff_vive_mxfi_profile(uint64_t job,uint64_t profile,uint64_t level,uint64_t has_level);
bool ff_vive_mxfi_avc_label(uint64_t i,uint64_t *size,uint64_t *profile,uint64_t *fields,uint64_t *intra);
bool ff_vive_mxfi_sps(uint64_t job,uint64_t offset,uint64_t n,uint64_t *valid,uint64_t *fields,uint64_t *sar);
bool ff_vive_mxfi_slice(uint64_t job,uint64_t offset,uint64_t *kind);
bool ff_vive_mxfi_ffv1_fields(uint64_t job,uint64_t *order,uint64_t *w,uint64_t *h,uint64_t *sn,uint64_t *sd,uint64_t *rgb);
bool ff_vive_mxfi_ffv1_finish(uint64_t job,uint64_t v,uint64_t micro,uint64_t has_micro,uint64_t ordered,uint64_t dominance,uint64_t num,uint64_t den,uint64_t rgba);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mxfi_prores(uint64_t x0, uint64_t x1, uint64_t *result0, uint64_t *result1);
bool vive_mxfi_dnxhd(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, const uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4);
bool vive_mxfi_dv(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4);
bool vive_mxfi_jpeg2000(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t *result);
bool vive_mxfi_mpeg2(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_mxfi_ffv1(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1);
bool vive_mxfi_sps(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_mxfi_slice(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t *result);
bool vive_mxfi_avc(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
#endif
#endif
