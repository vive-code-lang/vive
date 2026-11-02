// SPDX-License-Identifier: LGPL-2.1-or-later
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

static double as_double(uint64_t word) { double value; memcpy(&value, &word, sizeof(value)); return value; }
static uint64_t as_word(double value) { uint64_t word; memcpy(&word, &value, sizeof(word)); return word; }
bool ff_vive_geq_accumulate(uint64_t sum, uint64_t sample, uint64_t bytes, uint64_t *value) {
    float pixel;
    uint32_t bits = (uint32_t)sample;
    memcpy(&pixel, &bits, sizeof(pixel));
    *value = as_word(as_double(sum) + (bytes == 4 ? (double)pixel : (double)sample));
    return true;
}
bool ff_vive_geq_add(uint64_t left, uint64_t right, uint64_t *value) {
    *value = as_word(as_double(left) + as_double(right));
    return true;
}
