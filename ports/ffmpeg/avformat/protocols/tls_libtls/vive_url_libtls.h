/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_LIBTLS_H
#define FFMPEG_VIVE_URL_LIBTLS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_url_libtls_callback(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_libtls_open(uint64_t, uint64_t, uint64_t *);
bool vive_url_libtls_close(uint64_t);
bool vive_url_libtls_io(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_libtls_init(uint64_t ref);
bool ff_vive_libtls_child_open(uint64_t ref, uint64_t *status);
bool ff_vive_libtls_options(uint64_t ref, uint64_t *server, uint64_t *ca, uint64_t *cert,
                            uint64_t *key, uint64_t *verify);
bool ff_vive_libtls_session_new(uint64_t ref, uint64_t server);
bool ff_vive_libtls_config_new(uint64_t ref);
bool ff_vive_libtls_config_set(uint64_t ref, uint64_t field);
bool ff_vive_libtls_no_verify(uint64_t ref);
bool ff_vive_libtls_configure(uint64_t ref);
bool ff_vive_libtls_establish(uint64_t ref, uint64_t server);
bool ff_vive_libtls_config_release(uint64_t ref);
bool ff_vive_libtls_release(uint64_t ref, uint64_t session);
bool ff_vive_libtls_has_session(uint64_t ref, uint64_t *present);
bool ff_vive_libtls_log(uint64_t ref, uint64_t config);
bool ff_vive_libtls_io(uint64_t ref, uint64_t write, uint64_t *code);
#endif
