/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_NETWORK_SUPPORT_H
#define FFMPEG_VIVE_NETWORK_SUPPORT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_net_wait_once(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_net_wait_timeout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_net_sleep_interruptible(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_revents(uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_interrupt(uint64_t, uint64_t *);
bool ff_vive_net_clock(uint64_t *);
bool ff_vive_net_poll(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_sleep(uint64_t);
bool vive_net_socket(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_net_listen_socket(uint64_t, uint64_t *);
bool vive_net_accept_socket(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_net_listen_bind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_net_listen_connect(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_net_multicast(uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_error(uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_connect(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_close_fd(uint64_t);
bool ff_vive_net_nonblock(uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_notice(uint64_t, uint64_t, uint64_t);
bool ff_vive_net_create(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_net_fd_cloexec(uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_fd_sigpipe(uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_reuse(uint64_t, uint64_t *);
bool ff_vive_net_bind(uint64_t, uint64_t *);
bool ff_vive_net_listen(uint64_t, uint64_t *);
bool ff_vive_net_accept(uint64_t, uint64_t *);
bool vive_net_no_proxy(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_net_connect_race(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_address_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_net_next(uint64_t, uint64_t *);
bool ff_vive_net_family(uint64_t, uint64_t *);
bool ff_vive_net_set_next(uint64_t, uint64_t);
bool ff_vive_net_race_socket(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_net_customize(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_net_publish(uint64_t, uint64_t);
bool ff_vive_net_watch(uint64_t, uint64_t, uint64_t);
#endif
