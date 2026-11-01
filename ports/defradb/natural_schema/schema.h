// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_NATURAL_SCHEMA_H
#define VIVE_DEFRADB_NATURAL_SCHEMA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Scan one independent scalar-shaped declaration in a body of at most 4096
   bytes. next skips separators to the following token or EOF. All offsets
   refer to the original body. Field kind names need not be bound yet. */
bool vive_natural_sdl_declaration(const uint8_t *text, size_t size, uint64_t start,
                                  uint64_t *next, uint64_t *name_at, uint64_t *name_len);

#endif
