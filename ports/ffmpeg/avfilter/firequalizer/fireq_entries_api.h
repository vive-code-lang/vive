/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIREQ_ENTRIES_API_H
#define VIVE_FIREQ_ENTRIES_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_fireq_entry(uint8_t *entries, size_t bytes, uint64_t count, uint64_t saved_error,
                      uint64_t invalid, uint64_t frequency, uint64_t gain, uint64_t big,
                      uint64_t *next, uint64_t *error, uint64_t *issue);
bool vive_fireq_linear(const uint8_t *entries, size_t bytes, uint64_t frequency, uint64_t big,
                       uint64_t *result);
bool vive_fireq_cubic(const uint8_t *entries, size_t bytes, uint64_t frequency, uint64_t big,
                      uint64_t *result);
#endif
