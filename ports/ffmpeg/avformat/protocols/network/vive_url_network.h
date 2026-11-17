/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_NETWORK_H
#define FFMPEG_VIVE_URL_NETWORK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_gopher_open(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_gopher_request(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_gopher_close(uint64_t);
bool ff_vive_gopher_connect(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_gopher_send(uint64_t, uint64_t, uint64_t *);
bool ff_vive_gopher_unsupported(uint64_t, uint64_t);

bool vive_url_unix_close(uint64_t, uint64_t, uint64_t);
bool vive_url_socket_io(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_socket_close(uint64_t);
bool ff_vive_socket_transfer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_socket_wait(uint64_t, uint64_t, uint64_t *);
bool vive_url_unix_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_unix_address(uint64_t, uint64_t);
bool ff_vive_unix_bind(uint64_t, uint64_t, uint64_t *);
bool ff_vive_unix_connect(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_unix_listen(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_unix_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_unix_socket(uint64_t, uint64_t *);
bool ff_vive_unix_timeout(uint64_t, uint64_t);
bool ff_vive_unix_unlink(uint64_t);
#endif
