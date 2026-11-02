// SPDX-License-Identifier: LGPL-2.1-or-later
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

bool ff_vive_expr_long(uint64_t bits, uint64_t *result) {
    double value;
    memcpy(&value, &bits, sizeof(value));
    *result = (uint64_t)(long)value;
    return true;
}
