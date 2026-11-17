/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_APPLE_TLS_H
#define FFMPEG_VIVE_URL_APPLE_TLS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_url_apple_tls_open(uint64_t, uint64_t *);
bool vive_url_apple_tls_callback(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_apple_tls_io(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_apple_tls_close(uint64_t, uint64_t *);

bool ff_vive_apple_open_socket(uint64_t ref, uint64_t *result);
bool ff_vive_apple_options(uint64_t ref, uint64_t *listening, uint64_t *verify, uint64_t *ca, uint64_t *cert);
bool ff_vive_apple_context(uint64_t ref, uint64_t listening);
bool ff_vive_apple_statuses(uint64_t ref, uint64_t *waiting, uint64_t *auth,
                            uint64_t *graceful, uint64_t *silent, uint64_t *chain, uint64_t *bad_cert);
bool ff_vive_apple_error(uint64_t kind, uint64_t *error);
bool ff_vive_apple_report(uint64_t ref, uint64_t kind, uint64_t value);
bool ff_vive_apple_peer(uint64_t ref, uint64_t *result);
bool ff_vive_apple_anchors(uint64_t ref, uint64_t *result);
bool ff_vive_apple_evaluate(uint64_t ref, uint64_t *result, uint64_t *decision);
bool ff_vive_apple_release_peer(uint64_t ref);
bool ff_vive_apple_pem_begin(uint64_t ref, uint64_t kind, uint64_t *result);
bool ff_vive_apple_pem_open(uint64_t ref, uint64_t kind, uint64_t *result);
bool ff_vive_apple_pem_size(uint64_t ref, uint64_t *result);
bool ff_vive_apple_pem_alloc(uint64_t ref, uint64_t size);
bool ff_vive_apple_pem_read(uint64_t ref, uint64_t size, uint64_t *result);
bool ff_vive_apple_pem_import(uint64_t ref, uint64_t kind, uint64_t size, uint64_t *result, uint64_t *items);
bool ff_vive_apple_pem_end(uint64_t ref);
bool ff_vive_apple_identity(uint64_t ref);
bool ff_vive_apple_set_identity(uint64_t ref, uint64_t *result);
bool ff_vive_apple_release_identity(uint64_t ref);
bool ff_vive_apple_configure(uint64_t ref, uint64_t which, uint64_t *result);
bool ff_vive_apple_handshake(uint64_t ref, uint64_t *result);
bool ff_vive_apple_buffered(uint64_t ref, uint64_t *available);
bool ff_vive_apple_crypt(uint64_t ref, uint64_t writing, uint64_t size, uint64_t *status, uint64_t *processed);
bool ff_vive_apple_last_error(uint64_t ref, uint64_t *result);
bool ff_vive_apple_close(uint64_t ref);
#endif
