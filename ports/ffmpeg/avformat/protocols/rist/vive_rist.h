/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_rist_error(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_rist_close(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_rist_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_rist_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_rist_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rist_release(uint64_t, uint64_t *);
bool ff_vive_rist_logging(uint64_t, uint64_t *);
bool ff_vive_rist_max(uint64_t, uint64_t);
bool ff_vive_rist_create(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rist_defaults(uint64_t, uint64_t *);
bool ff_vive_rist_parse(uint64_t, uint64_t *);
bool ff_vive_rist_fifo(uint64_t, uint64_t *);
bool ff_vive_rist_settings(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rist_notice(uint64_t, uint64_t);
bool ff_vive_rist_secret(uint64_t);
bool ff_vive_rist_key(uint64_t, uint64_t);
bool ff_vive_rist_recovery(uint64_t, uint64_t);
bool ff_vive_rist_peer(uint64_t, uint64_t *);
bool ff_vive_rist_start(uint64_t, uint64_t *);
bool ff_vive_rist_receive(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rist_copy(uint64_t, uint64_t);
bool ff_vive_rist_free_block(uint64_t);
bool ff_vive_rist_send(uint64_t, uint64_t *);
