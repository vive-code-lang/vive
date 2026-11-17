/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LCEVC_DECODE_FRAMES_H
#define VIVE_LCEVC_DECODE_FRAMES_H
#include <stdint.h>
#include <stdbool.h>

bool ff_vive_lcdf_open_decoder(uint64_t, uint64_t *);
bool ff_vive_lcdf_side_data(uint64_t, uint64_t *);
bool ff_vive_lcdf_active(uint64_t, uint64_t);
bool ff_vive_lcdf_parse(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lcdf_save_base(uint64_t);
bool ff_vive_lcdf_dimensions(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcdf_new_holder(uint64_t);
bool ff_vive_lcdf_new_frame(uint64_t);
bool ff_vive_lcdf_free_holder(uint64_t);
bool ff_vive_lcdf_retain(uint64_t);
bool ff_vive_lcdf_output_format(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcdf_restore_base(uint64_t);
bool ff_vive_lcdf_allocate_output(uint64_t, uint64_t *);
bool ff_vive_lcdf_release_frame(uint64_t);
bool ff_vive_lcdf_validate(uint64_t);
bool ff_vive_lcdf_attach(uint64_t);
bool ff_vive_lcdf_copy_decoder(uint64_t);
bool ff_vive_lcdf_copy_dimensions(uint64_t);
bool ff_vive_lcdf_release_decoder(uint64_t);
bool vive_lcdf_requested(uint64_t, uint64_t, uint64_t *);
bool vive_lcdf_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcdf_prepare(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcdf_attach(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcdf_sync(uint64_t);
bool vive_lcdf_close(uint64_t);
#endif
