/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ECHO_H
#define VIVE_FFMPEG_ECHO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_echo_slots(const uint8_t *, size_t, uint64_t *);
bool vive_echo_parse(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_echo_validate(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_echo_init(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ve_scan(const uint8_t *, size_t, uint64_t *);
bool ve_capacities(uint64_t, uint64_t *, uint64_t *);
bool ve_reserve_options(uint64_t, uint64_t, uint64_t);
bool ve_parse(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ve_reserve_offsets(uint64_t, uint64_t);
bool ve_validate(uint64_t, uint64_t *, uint64_t *);
bool ve_problem(uint64_t, uint64_t, uint64_t, uint64_t);
bool ve_start(uint64_t);

bool vive_echo_config(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_echo_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                   const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                   uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_echo_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ve_downstream(uint64_t, uint64_t *);
bool ve_stop(uint64_t, uint64_t);
bool ve_consume(uint64_t, uint64_t *, uint64_t *);
bool ve_ack(uint64_t, uint64_t *);
bool ve_eof(uint64_t);
bool ve_finish(uint64_t);
bool ve_wanted(uint64_t, uint64_t *);
bool ve_request(uint64_t);
bool ve_info(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ve_new(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ve_silence(uint64_t, uint64_t, uint64_t *);
bool ve_set_tail(uint64_t, uint64_t);
bool ve_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ve_set_clock(uint64_t, uint64_t, uint64_t);
bool ve_stamp(uint64_t, uint64_t);
bool ve_discard(uint64_t);
bool ve_send(uint64_t, uint64_t, uint64_t *);
#endif
