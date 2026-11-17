/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_SCTP_H
#define FFMPEG_VIVE_URL_SCTP_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_url_sctp_open(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_sctp_read(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_sctp_write(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_sctp_scheme(const uint8_t *, size_t, uint64_t *);
bool ff_vive_sctp_query(uint64_t ref, uint64_t at, uint64_t *status);
bool ff_vive_sctp_resolve(uint64_t ref);
bool ff_vive_sctp_options(uint64_t ref, uint64_t *listener, uint64_t *streams);
bool ff_vive_sctp_next(uint64_t ref, uint64_t *more);
bool ff_vive_sctp_socket(uint64_t ref, uint64_t *fd);
bool ff_vive_sctp_accept(uint64_t ref, uint64_t fd, uint64_t *accepted);
bool ff_vive_sctp_connect(uint64_t ref, uint64_t fd, uint64_t *status);
bool ff_vive_sctp_events(uint64_t ref, uint64_t fd);
bool ff_vive_sctp_stream_limit(uint64_t ref, uint64_t fd, uint64_t streams);
bool ff_vive_sctp_close(uint64_t fd);
bool ff_vive_sctp_install(uint64_t ref, uint64_t fd);
bool ff_vive_sctp_notice(uint64_t ref, uint64_t kind);
bool ff_vive_sctp_poll(uint64_t ref, uint64_t writing, uint64_t *status, uint64_t *ready);
bool ff_vive_sctp_receive(uint64_t ref, uint8_t *data, size_t size, uint64_t tagged, uint64_t *status, uint64_t *stream);
bool ff_vive_sctp_transmit(uint64_t ref, const uint8_t *data, size_t size, uint64_t tagged, uint64_t stream, uint64_t *status);
#endif
