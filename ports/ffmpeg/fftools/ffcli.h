/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFTOOLS_CLI_H
#define VIVE_FFTOOLS_CLI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ff_cli_split(uint64_t, uint64_t, uint64_t *);
bool vive_ff_cli_key(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_ff_cli_apply(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_cli_flat(uint64_t, uint64_t, uint64_t *);
bool ffcli_flat_head(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffcli_flat_option(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffcli_flat_operand(uint64_t, uint64_t, uint64_t *);
bool ffcli_flags(uint64_t, uint64_t, uint64_t *);
bool ffcli_write(uint64_t, uint64_t, uint64_t *);
bool ffcli_wrong_group(uint64_t, uint64_t, uint64_t *);
bool ffcli_read(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffcli_lookup(uint64_t, uint64_t, uint64_t *);
bool ffcli_group(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffcli_add(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffcli_avopt(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffcli_negative(uint64_t, uint64_t, uint64_t *);
bool ffcli_error(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
