/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HW_AVC_REFS_H
#define VIVE_HW_AVC_REFS_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
bool vive_hwa_ref_lists(const uint8_t *pictures, size_t pictures_len,
                        uint8_t *list0, size_t list0_len, uint8_t *list1, size_t list1_len,
                        uint64_t count, uint64_t kind, uint64_t current_poc, uint64_t big,
                        uint64_t *lists);
#endif
