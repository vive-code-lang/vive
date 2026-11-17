/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_ICECAST_H
#define FFMPEG_VIVE_URL_ICECAST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_url_icecast_open(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_icecast_content(const uint8_t *, size_t, uint64_t *);
bool vive_url_icecast_write(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_icecast_close(uint64_t);
bool ff_vive_ice_length(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ice_header(uint64_t, uint64_t);
bool ff_vive_ice_finish_headers(uint64_t, uint64_t *);
bool ff_vive_ice_option(uint64_t, uint64_t, uint64_t);
bool ff_vive_ice_password(uint64_t, uint64_t);
bool ff_vive_ice_open_notice(uint64_t, uint64_t);
bool ff_vive_ice_media_notice(uint64_t, uint64_t);
bool ff_vive_ice_open_child(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ice_write_child(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_ice_close_child(uint64_t);
#endif
