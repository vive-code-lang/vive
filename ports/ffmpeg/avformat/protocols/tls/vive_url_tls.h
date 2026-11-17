/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_TLS_H
#define FFMPEG_VIVE_URL_TLS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_url_tls_underlying(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_url_tls_read_all(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_tls_http_proxy(const uint8_t *, size_t, uint64_t *);
bool ff_vive_tls_query(uint64_t ref, uint64_t at, uint64_t *status);
bool ff_vive_tls_fields(uint64_t ref, uint64_t *port, uint64_t *datagram, uint64_t *listen,
                        uint64_t *mtu, uint64_t *host_given);
bool ff_vive_tls_query_listen(uint64_t ref, uint64_t at, uint64_t *found);
bool ff_vive_tls_set_listen(uint64_t ref);
bool ff_vive_tls_numeric_host(uint64_t ref);
bool ff_vive_tls_default_host(uint64_t ref);
bool ff_vive_tls_proxy_settings(uint64_t ref, uint64_t *bypass, uint64_t *http);
bool ff_vive_tls_direct(uint64_t ref, uint64_t datagram, uint64_t wildcard, uint64_t at, uint64_t synthetic);
bool ff_vive_tls_proxy(uint64_t ref);
bool ff_vive_tls_number(uint64_t ref, uint64_t field, uint64_t value);
bool ff_vive_tls_local_address(uint64_t ref);
bool ff_vive_tls_open_child(uint64_t ref, uint64_t datagram, uint64_t *status);
bool ff_vive_tls_input_open(uint64_t ref, uint64_t *status);
bool ff_vive_tls_input_read(uint64_t ref, uint8_t *data, size_t size, uint64_t *got);
bool ff_vive_tls_append(uint64_t ref, const uint8_t *data, size_t size);
bool ff_vive_tls_input_notice(uint64_t ref, uint64_t event, uint64_t size);
bool ff_vive_tls_input_close(uint64_t ref);
#endif
