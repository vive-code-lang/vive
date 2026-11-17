/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_LOGGING_H
#define VIVE_FFMPEG_LOGGING_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_avlog_parts(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vive_avlog_join(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
                     uint8_t *,size_t,uint64_t *);
bool vive_avlog_terminal(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_avlog_present(uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t);
bool vive_avlog_utf16(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);
bool vive_avlog_filter(uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_avlog_history(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vive_avlog_emit(uint64_t,uint64_t,uint64_t);

bool ff_vfp_init(uint64_t,uint64_t,uint64_t);
bool ff_vfp_flags(uint64_t *);
bool ff_vfp_prefix_get(uint64_t,uint64_t *);
bool ff_vfp_prefix_set(uint64_t,uint64_t);
bool ff_vfp_parent(uint64_t,uint64_t *);
bool ff_vfp_class(uint64_t,uint64_t *);
bool ff_vfp_version(uint64_t,uint64_t *);
bool ff_vfp_kind(uint64_t,uint64_t *);
bool ff_vfp_callback(uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vfp_caption(uint64_t,uint64_t,uint64_t,uint64_t);
bool ff_vfp_clock(uint64_t *);
bool ff_vfp_calendar(uint64_t,uint64_t,uint64_t *);
bool ff_vfp_time(uint64_t,uint64_t,uint64_t);
bool ff_vfp_level(uint64_t,uint64_t);
bool ff_vfp_message(uint64_t);
bool ff_vfp_status(uint64_t,uint64_t,uint64_t *,uint64_t *);

bool ff_vlt_tty(uint64_t *);
bool ff_vlt_state(uint64_t *,uint64_t *,uint64_t *);
bool ff_vlt_write(const uint8_t *,size_t,const uint8_t *,size_t);
bool ff_vlt_attr(uint64_t,uint64_t);
bool ff_vlt_wide(const uint8_t *,size_t);

bool ff_vld_prepare(uint64_t,uint64_t,uint64_t *,uint64_t *);
bool ff_vld_tty(uint64_t *);
bool ff_vld_history(uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool ff_vld_repeat(uint64_t,uint64_t);
bool ff_vld_part(uint64_t,uint64_t,uint64_t,uint64_t);
bool ff_vld_trace(void);
#include "routing_api.h"
#endif
