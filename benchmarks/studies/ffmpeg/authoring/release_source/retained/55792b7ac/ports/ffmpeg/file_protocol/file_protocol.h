/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FILE_PROTOCOL_H
#define VIVE_FILE_PROTOCOL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_protocol_open(uint8_t *slot, size_t slot_len, const uint8_t *url, size_t url_len, uint64_t host,
                        uint64_t protocol, uint64_t flags, uint64_t configured_fd, uint64_t truncate,
                        uint64_t packet_size, uint64_t seekable, uint64_t prior_min, uint64_t prior_max,
                        uint64_t long_max, uint64_t invalid, uint64_t *fd, uint64_t *streamed,
                        uint64_t *minimum, uint64_t *maximum, uint64_t *result);
bool vive_protocol_close(uint8_t *slot, size_t size, uint64_t *result);
bool vive_protocol_handle(const uint8_t *slot, size_t size, uint64_t *fd);
bool vive_protocol_window(const uint8_t *slot, size_t size, const uint8_t *buf, size_t len, uint64_t block,
                          uint64_t *fd, uint64_t *count);
bool vive_protocol_io_result(uint64_t actual, uint64_t error, uint64_t reading, uint64_t follow,
                             uint64_t eof, uint64_t again, uint64_t *result);
bool vive_protocol_seek(const uint8_t *slot, size_t size, uint64_t pos, uint64_t whence,
                        uint64_t size_query, uint64_t *result);
bool vive_protocol_check(uint64_t host, const uint8_t *url, size_t size, uint64_t mask, uint64_t *result);

bool ff_vive_proto_open(uint64_t host, uint64_t offset, uint64_t mode, uint64_t truncate, uint64_t *result);
bool ff_vive_proto_dup(uint64_t host, uint64_t original, uint64_t *result);
bool ff_vive_proto_stat(uint64_t fd, uint64_t *kind, uint64_t *size, uint64_t *result);
bool ff_vive_proto_close(uint64_t fd, uint64_t *result);
bool ff_vive_proto_seek(uint64_t fd, uint64_t pos, uint64_t whence, uint64_t *result);
bool ff_vive_proto_access(uint64_t host, uint64_t offset, uint64_t which, uint64_t *result);
#endif
