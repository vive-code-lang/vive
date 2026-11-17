/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PICTURE_METADATA_H
#define VIVE_PICTURE_METADATA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_prores_options(uint64_t, uint64_t, uint64_t *);
bool vive_prores_edit(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hapqa_texture(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_dv_marker_init(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_dv_marker_next(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_dv_marker_write(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

bool vive_prores_packet(uint64_t, uint64_t, uint64_t *);
bool vive_hapqa_packet(uint64_t, uint64_t, uint64_t *);
bool vive_dv_marker_packet(uint64_t, uint64_t, uint64_t *);

bool ff_vive_pic_receive(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pic_writable(uint64_t, uint64_t *);
bool ff_vive_pic_unref(uint64_t);
bool ff_vive_pic_slice(uint64_t, uint64_t, uint64_t);
bool ff_vive_pic_edit_colors(uint64_t, uint64_t);
bool ff_vive_pic_texture(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_pic_first_match(uint64_t, uint64_t, uint64_t *);
bool ff_vive_pic_mark(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_pic_report(uint64_t, uint64_t, uint64_t);
#endif
