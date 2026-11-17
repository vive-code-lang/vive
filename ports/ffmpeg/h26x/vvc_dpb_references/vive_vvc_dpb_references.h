/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DPB_REFERENCES_H
#define VIVE_VVC_DPB_REFERENCES_H
#include <stdint.h>
#include <stdbool.h>

bool vive_vdr_frame(uint64_t job);
bool vive_vdr_slice(uint64_t job);
bool vive_vdr_short_poc(uint64_t base, uint64_t weighted, uint64_t index, uint64_t magnitude, uint64_t negative, uint64_t *poc);
bool ff_vdr_current(uint64_t job, uint64_t *frame);
bool ff_vdr_dpb_count(uint64_t job, uint64_t *count);
bool ff_vdr_dpb_frame(uint64_t job, uint64_t index, uint64_t *frame);
bool ff_vdr_release(uint64_t job, uint64_t frame);
bool ff_vdr_mark(uint64_t frame, uint64_t kind);
bool ff_vdr_find(uint64_t job, uint64_t poc, uint64_t msb, uint64_t *frame);
bool ff_vdr_missing(uint64_t job, uint64_t poc, uint64_t *frame);
bool ff_vdr_recovery(uint64_t job, uint64_t *nal, uint64_t *suppress, uint64_t *pending, uint64_t *allow_corrupt, uint64_t *show_all);
bool ff_vdr_frame_poc(uint64_t frame, uint64_t *poc);
bool ff_vdr_corrupt(uint64_t frame, uint64_t *corrupt);
bool ff_vdr_set_corrupt(uint64_t frame);
bool ff_vdr_shape(uint64_t frame, uint64_t *subpics, uint64_t *min_cb, uint64_t *ctb);
bool ff_vdr_axis(uint64_t frame, uint64_t side, uint64_t *extent, uint64_t *coded, uint64_t *maximum, uint64_t *before, uint64_t *after);
bool ff_vdr_candidate(uint64_t job, uint64_t lx, uint64_t index, uint64_t frame, uint64_t poc, uint64_t kind, uint64_t scaled);
bool ff_vdr_scale(uint64_t job, uint64_t lx, uint64_t i, uint64_t x, uint64_t y);
bool ff_vdr_count(uint64_t job, uint64_t lx, uint64_t *count, uint64_t *capacity);
bool ff_vdr_set_count(uint64_t job, uint64_t lx, uint64_t count);
bool ff_vdr_slice_range(uint64_t job, uint64_t *i, uint64_t *cap, uint64_t *ctus);
bool ff_vdr_bind_ctu(uint64_t job, uint64_t i, uint64_t slice);
bool ff_vdr_bind_slice(uint64_t job);
bool ff_vdr_headers(uint64_t job, uint64_t *in_ph, uint64_t *ph, uint64_t *sh, uint64_t *poc, uint64_t *modulus, uint64_t *weighted, uint64_t *tmvp, uint64_t *l0, uint64_t *index, uint64_t *ctb);
bool ff_vdr_syntax(uint64_t lists, uint64_t lx, uint64_t *n, uint64_t *in_header);
bool ff_vdr_entry(uint64_t lists, uint64_t lx, uint64_t i, uint64_t *inter, uint64_t *st, uint64_t *mag, uint64_t *negative);
bool ff_vdr_long(uint64_t lists, uint64_t lx, uint64_t j, uint64_t *inl, uint64_t *hdr, uint64_t *present, uint64_t *cycle);
bool ff_vdr_unsupported(uint64_t job);
bool ff_vdr_col_candidate(uint64_t job, uint64_t lx, uint64_t i, uint64_t *frame, uint64_t *scaled);
bool ff_vdr_set_col(uint64_t job, uint64_t frame);
#endif
