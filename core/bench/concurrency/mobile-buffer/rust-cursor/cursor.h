/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef RESOURCE_FIXTURE_CURSOR_H
#define RESOURCE_FIXTURE_CURSOR_H

#include <stdbool.h>
#include <stdint.h>

bool rf_cursor_open(uint64_t start, uint64_t count, uint64_t *out_handle);
bool rf_cursor_next(uint64_t handle, uint64_t *out_word);
bool rf_cursor_close(uint64_t handle);
uint64_t rf_cursor_live_for_test(void);

#endif
