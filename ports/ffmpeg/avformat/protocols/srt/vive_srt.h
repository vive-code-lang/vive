/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_srt_error(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_url_srt_open(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_srt_io(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_srt_close(uint64_t, uint64_t);
bool ff_vive_srt_startup(uint64_t *);
bool ff_vive_srt_query(uint64_t, uint64_t, uint64_t *);
bool ff_vive_srt_split(uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_srt_notice(uint64_t, uint64_t, uint64_t);
bool ff_vive_srt_timeout(uint64_t, uint64_t);
bool ff_vive_srt_resolve(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_srt_create(uint64_t, uint64_t *);
bool ff_vive_srt_last(uint64_t, uint64_t *);
bool ff_vive_srt_option_value(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_srt_option(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_srt_buffers(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_srt_set_buffer(uint64_t, uint64_t, uint64_t);
bool ff_vive_srt_async(uint64_t, uint64_t, uint64_t *);
bool ff_vive_srt_epoll(uint64_t *);
bool ff_vive_srt_watch(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_srt_release_epoll(uint64_t);
bool ff_vive_srt_reuse(uint64_t, uint64_t *);
bool ff_vive_srt_bind(uint64_t, uint64_t, uint64_t *);
bool ff_vive_srt_listen(uint64_t, uint64_t *);
bool ff_vive_srt_interrupt(uint64_t, uint64_t *);
bool ff_vive_srt_poll(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_srt_now(uint64_t *);
bool ff_vive_srt_accept(uint64_t, uint64_t *);
bool ff_vive_srt_stream_name(uint64_t, uint64_t);
bool ff_vive_srt_close_fd(uint64_t);
bool ff_vive_srt_rendezvous_bind(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_srt_connect(uint64_t, uint64_t, uint64_t *);
bool ff_vive_srt_more(uint64_t, uint64_t *);
bool ff_vive_srt_payload(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_srt_max(uint64_t, uint64_t);
bool ff_vive_srt_connected(uint64_t, uint64_t, uint64_t);
bool ff_vive_srt_free_addrs(uint64_t);
bool ff_vive_srt_next(uint64_t);
bool ff_vive_srt_cleanup(void);
bool ff_vive_srt_transfer(uint64_t, uint64_t, uint64_t, uint64_t *);
