/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_TCP_H
#define FFMPEG_VIVE_TCP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_tcp_accept(uint64_t, uint64_t *);
bool vive_url_tcp_configure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_tcp_open(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_tcp_shutdown(uint64_t, uint64_t, uint64_t *);
bool vive_url_tcp_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tcp_accept(uint64_t, uint64_t *);
bool ff_vive_tcp_advance(uint64_t, uint64_t *);
bool ff_vive_tcp_bind_listen(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tcp_commit(uint64_t, uint64_t);
bool ff_vive_tcp_commit_client(uint64_t, uint64_t);
bool ff_vive_tcp_connect(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tcp_create_client(uint64_t, uint64_t *);
bool ff_vive_tcp_drop_client(uint64_t);
bool ff_vive_tcp_free_addresses(uint64_t);
bool ff_vive_tcp_initial(uint64_t, uint64_t);
bool ff_vive_tcp_listen(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tcp_local_bind(uint64_t, uint64_t *);
bool ff_vive_tcp_local_lookup(uint64_t, uint64_t *);
bool ff_vive_tcp_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_tcp_options(uint64_t, uint64_t);
bool ff_vive_tcp_query(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tcp_resolve(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tcp_set_option(uint64_t, uint64_t);
bool ff_vive_tcp_settings(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tcp_shutdown(uint64_t, uint64_t, uint64_t *);
bool ff_vive_tcp_socket(uint64_t, uint64_t *);
bool ff_vive_tcp_timeout(uint64_t, uint64_t);
bool ff_vive_tcp_tune_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_tcp_window(uint64_t, uint64_t *);
#endif
