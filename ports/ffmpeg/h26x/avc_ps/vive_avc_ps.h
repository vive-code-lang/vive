/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_PS_H
#define VIVE_FFMPEG_AVC_PS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "avc_ps_sps.h"

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_ps_clear(uint64_t, uint64_t, uint64_t);
bool vive_avc_ps_pps(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_avc_ps_chroma_qp(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_avc_ps_dequant(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_ps_matrices(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
bool ff_vive_avpps_new(uint64_t, uint64_t *);
bool ff_vive_avpps_free(uint64_t);
bool ff_vive_avpps_input(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avpps_copy(uint64_t, uint64_t);
bool ff_vive_avpps_append(uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_ids(uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_bind(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_avpps_header(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_map_type(uint64_t, uint64_t);
bool ff_vive_avpps_refs(uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_weights(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_flags(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_inherit(uint64_t);
bool ff_vive_avpps_transform(uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_scaling(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avpps_second(uint64_t, uint64_t);
bool ff_vive_avpps_qp(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_dequant(uint64_t);
bool ff_vive_avpps_diff(uint64_t, uint64_t);
bool ff_vive_avpps_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avpps_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_avps_drop_sps(uint64_t, uint64_t);
bool ff_vive_avps_drop_pps(uint64_t, uint64_t);
bool ff_vive_avps_drop_active(uint64_t);
bool ff_vive_avps_scaling_diagnostic(uint64_t);

#endif
