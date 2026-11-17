/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PARSER_CLOCK_H
#define VIVE_PARSER_CLOCK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_parser_accept(const uint8_t *, size_t, uint64_t, uint64_t);

bool vive_parser_close(uint64_t);
bool vive_parser_fetch(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_parser_open(uint64_t, uint64_t *);
bool vive_parser_process(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vpcl_begin(uint64_t, uint64_t, uint64_t);
bool vpcl_clear_stamp(uint64_t, uint64_t, uint64_t);
bool vpcl_close(uint64_t);
bool vpcl_context(uint64_t, uint64_t *);
bool vpcl_defaults(uint64_t, uint64_t, uint64_t);
bool vpcl_end(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vpcl_init(uint64_t, uint64_t, uint64_t *);
bool vpcl_next(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vpcl_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vpcl_parse(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vpcl_private(uint64_t, uint64_t, uint64_t *);
bool vpcl_release(uint64_t);
bool vpcl_remember(uint64_t);
bool vpcl_seed(uint64_t, uint64_t, uint64_t);
bool vpcl_set_stamp(uint64_t, uint64_t, uint64_t);
bool vpcl_set_video(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vpcl_video(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
