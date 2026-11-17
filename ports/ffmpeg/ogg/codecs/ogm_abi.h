/* SPDX-License-Identifier: MIT */
#ifndef VIVE_OGG_OGM_H
#define VIVE_OGG_OGM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_ogm_comment(uint64_t context, const uint8_t *data, size_t size);
bool ff_vive_ogm_video(uint64_t context, uint64_t tag, uint64_t *id);
bool ff_vive_ogm_audio(uint64_t context, uint64_t tag, uint64_t *id);
bool ff_vive_ogm_text(uint64_t context, uint64_t *id);
bool ff_vive_ogm_tag(uint64_t context, uint64_t tag);
bool ff_vive_ogm_parser(uint64_t context, uint64_t mode);
bool ff_vive_ogm_invalid_clock(uint64_t context);
bool ff_vive_ogm_clock(uint64_t context, uint64_t num, uint64_t den);
bool ff_vive_ogm_dimensions(uint64_t context, uint64_t width, uint64_t height);
bool ff_vive_ogm_sound(uint64_t context, uint64_t channels, uint64_t bitrate, uint64_t rate);
bool ff_vive_ogm_extra(uint64_t context, const uint8_t *data, size_t size, uint64_t *code);
bool ff_vive_ogm_update(uint64_t context);

bool vive_ogg_ogm_read(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_ogm_read_dshow(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ogg_ogm_payload(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
