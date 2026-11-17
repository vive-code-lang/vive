/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_FRAME_OUTPUT_H
#define VIVE_MKV_FRAME_OUTPUT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_frame_skip_samples(uint8_t *, size_t, uint64_t);
bool vive_mkv_frame_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_mkv_f_kind(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_f_wavpack(uint64_t, uint64_t *);
bool ff_vive_mkv_f_prores(uint64_t, uint64_t *);
bool ff_vive_mkv_f_log(uint64_t, uint64_t);
bool ff_vive_mkv_f_release_output(uint64_t);
bool ff_vive_mkv_f_release_input(uint64_t);
bool ff_vive_mkv_f_detach(uint64_t);
bool ff_vive_mkv_f_props(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_f_attach(uint64_t, uint64_t *);
bool ff_vive_mkv_f_identify(uint64_t, uint64_t);
bool ff_vive_mkv_f_more_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_f_more(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_f_clear(uint64_t);
bool ff_vive_mkv_f_padding(uint64_t, uint64_t *);
bool ff_vive_mkv_f_rescale(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_f_padding_set(uint64_t, uint64_t);
bool ff_vive_mkv_f_dts(uint64_t, uint64_t);
bool ff_vive_mkv_f_pts(uint64_t, uint64_t);
bool ff_vive_mkv_f_position(uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_f_queue(uint64_t, uint64_t *);
#endif
