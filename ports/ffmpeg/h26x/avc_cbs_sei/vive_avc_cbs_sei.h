/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CBS_SEI_H
#define VIVE_AVC_CBS_SEI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_avsei_buffering_period(uint64_t, uint64_t);
bool vive_avsei_pic_timing(uint64_t, uint64_t, uint64_t);
bool vive_avsei_pan_scan_rect(uint64_t, uint64_t);
bool vive_avsei_recovery_point(uint64_t, uint64_t);
bool vive_avsei_film_grain(uint64_t, uint64_t, uint64_t);
bool vive_avsei_frame_packing(uint64_t, uint64_t);
bool vive_avsei_display_orientation(uint64_t, uint64_t);
bool vive_avsei_clock_count(uint64_t, uint64_t *);

#define AVSEI_FIELD(name, type, expr, caption, subs) \
    bool ff_avcsei_field_##name(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
                                uint64_t, uint64_t, uint64_t, uint64_t *);
#include "avc_sei_members.inc"
#undef AVSEI_FIELD

bool ff_avcsei_heading(uint64_t);
bool ff_avcsei_active(uint64_t, uint64_t *);
bool ff_avcsei_select(uint64_t, uint64_t, uint64_t *);
bool ff_avcsei_present(uint64_t, uint64_t, uint64_t *);
bool ff_avcsei_activate(uint64_t);
bool ff_avcsei_unavailable(uint64_t, uint64_t, uint64_t);
bool ff_avcsei_presence(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcsei_lengths(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcsei_timestamp(uint64_t, uint64_t, uint64_t *);
bool ff_avcsei_reserved(uint64_t);
bool ff_avcsei_colour(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
