/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_PS_SPS_H
#define VIVE_FFMPEG_AVC_PS_SPS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_ps_sps(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
bool ff_vive_asps_new(uint64_t, uint64_t *);
bool ff_vive_asps_drop(uint64_t);
bool ff_vive_asps_same(uint64_t, uint64_t, uint64_t *);
bool ff_vive_asps_install(uint64_t, uint64_t);
bool ff_vive_asps_options(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_asps_save(uint64_t, uint64_t);
bool ff_vive_asps_append(uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_defaults(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_format(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_scaling(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_asps_scaling_present(uint64_t, uint64_t);
bool ff_vive_asps_poc(uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_lsb(uint64_t, uint64_t);
bool ff_vive_asps_cycle(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_ref_offset(uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_image(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_asps_crop(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_vui_present(uint64_t, uint64_t);
bool ff_vive_asps_common_vui(uint64_t, uint64_t, uint64_t *);
bool ff_vive_asps_clock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_cpb(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_hrd_state(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_vui_flags(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_restriction(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_set_reorder(uint64_t, uint64_t);
bool ff_vive_asps_summary(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_asps_default_sar(uint64_t, uint64_t);
bool ff_vive_asps_debug(uint64_t);
bool ff_vive_asps_overread(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asps_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#endif
