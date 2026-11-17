/* SPDX-License-Identifier: MIT */
#ifndef VIVE_OGG_OGM_H
#define VIVE_OGG_OGM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_ogm_header(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_ogm_audio_tag(const uint8_t *, size_t, uint64_t *);
bool vive_ogg_ogm_parser(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *);
bool vive_ogg_ogm_clock(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_ogm_format(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_ogm_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_ogm_dshow(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                        uint64_t *, uint64_t *);
#endif
#endif
