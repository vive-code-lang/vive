/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_RC_QUANTIZER_API_H
#define VIVE_FFMPEG_RC_QUANTIZER_API_H
#include "equation_api.h"

bool vive_mpeg_rc_fps_q(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mpeg_rc_fps(uint64_t, uint64_t, uint64_t *);
bool vive_mpeg_rc_quant_limits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t *, uint64_t *);
bool vive_mpeg_rc_limit_delta(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_mpeg_rc_modify_quant(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t *);
bool vive_mpeg_rc_vbv_update(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool rcq_buffer(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool rcq_options(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool rcq_limit_log(uint64_t, uint64_t, uint64_t);
bool rcq_quant_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool rcq_vbv_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool rcq_store_index(uint64_t, uint64_t);
bool rcq_underflow_log(uint64_t, uint64_t);
bool rcq_stuffing_log(uint64_t, uint64_t);
#endif
