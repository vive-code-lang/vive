/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_DPB_SYNTAX_H
#define VIVE_FFMPEG_AVC_DPB_SYNTAX_H
#include <stdbool.h>
#include <stdint.h>
bool vdpx_bit(uint64_t, uint64_t *);
bool vdpx_skip_bit(uint64_t);
bool vdpx_ue31(uint64_t, uint64_t *);
bool vdpx_ue(uint64_t, uint64_t *);
bool vdpx_reorder_count(uint64_t, uint64_t, uint64_t);
bool vdpx_modification(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdpx_explicit(uint64_t, uint64_t);
bool vdpx_opcode(uint64_t, uint64_t, uint64_t);
bool vdpx_short(uint64_t, uint64_t, uint64_t);
bool vdpx_long(uint64_t, uint64_t, uint64_t);
bool vdpx_mark_count(uint64_t, uint64_t);
bool vdpx_report(uint64_t, uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_dpb_read_reordering(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_dpb_read_marking(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t);
#endif
#endif
