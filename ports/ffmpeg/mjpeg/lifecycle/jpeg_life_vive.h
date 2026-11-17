/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEG_LIFECYCLE_H
#define VIVE_MJPEG_LIFECYCLE_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool ff_vive_jlife_free_vlc(uint64_t, uint64_t, uint64_t);
bool ff_vive_jlife_build_vlc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_jlife_publish_table(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_jlife_new_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_jlife_prepare(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_jlife_tables(uint64_t, uint64_t *);
bool ff_vive_jlife_external_tables(uint64_t, uint64_t *);
bool ff_vive_jlife_external_error(uint64_t);
bool ff_vive_jlife_polarity(uint64_t, uint64_t, uint64_t);
bool ff_vive_jlife_smv_count(uint64_t, uint64_t);
bool ff_vive_jlife_smv_error(uint64_t);
bool ff_vive_jlife_avid(uint64_t);
bool ff_vive_jlife_flip(uint64_t);
bool ff_vive_jlife_single_field(uint64_t);
bool ff_vive_jlife_release(uint64_t, uint64_t, uint64_t);
bool ff_vive_jlife_flush(uint64_t, uint64_t, uint64_t);

bool vive_mjpeg_life_code_lengths(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_mjpeg_life_vlc_symbols(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mjpeg_life_store_table(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_mjpeg_life_defaults(uint64_t, uint64_t *);
bool vive_mjpeg_life_init(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mjpeg_life_close(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_life_flush(uint64_t);
#endif
