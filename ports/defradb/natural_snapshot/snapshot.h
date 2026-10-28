// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_NATURAL_SNAPSHOT_H
#define VIVE_NATURAL_SNAPSHOT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { NATURAL_SNAPSHOT_BYTES = 143 };
enum snapshot_status { SNAPSHOT_OK = 0, SNAPSHOT_MISSING = 9, SNAPSHOT_INVALID = 21 };
// A known CID with no visible row returns OK and zero output bytes.
enum snapshot_status natural_snapshot(const uint8_t doc[40], const uint8_t cid[36],
                                      bool show_deleted, uint8_t output[NATURAL_SNAPSHOT_BYTES],
                                      size_t *size);
#endif
