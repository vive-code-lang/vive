/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_MARKING_API_H
#define VIVE_AVC_MARKING_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_avcm_command(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcm_counts(uint64_t, uint64_t *, uint64_t *);
bool ff_avcm_extract(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_avcm_find(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_avcm_limits(uint64_t, uint64_t *, uint64_t *);
bool ff_avcm_long(uint64_t, uint64_t, uint64_t *);
bool ff_avcm_mark_recovered(uint64_t, uint64_t);
bool ff_avcm_num_ops(uint64_t, uint64_t *);
bool ff_avcm_picture(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcm_pps(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_avcm_print(uint64_t);
bool ff_avcm_put_first(uint64_t, uint64_t);
bool ff_avcm_put_long(uint64_t, uint64_t, uint64_t);
bool ff_avcm_recovery(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcm_remove_at(uint64_t, uint64_t);
bool ff_avcm_remove_long(uint64_t, uint64_t, uint64_t);
bool ff_avcm_remove_short(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_avcm_report(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_avcm_reset(uint64_t, uint64_t);
bool ff_avcm_set_num_ops(uint64_t, uint64_t);
bool ff_avcm_set_reference(uint64_t, uint64_t);
bool ff_avcm_settings(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_avcm_short(uint64_t, uint64_t, uint64_t *);
bool ff_avcm_write_unused(uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_mark_refs(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
#endif
#endif
