/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RANGE_CODER_H
#define VIVE_RANGE_CODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_rac_publish(uint64_t output, uint64_t offset, uint64_t touched, uint64_t leading, uint64_t repeated);
bool ff_vive_rac_byte(uint64_t input, uint64_t *byte);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rac_probabilities(uint8_t *, size_t, uint64_t zero, uint64_t one, uint64_t factor, uint64_t cap);
bool vive_rac_start(const uint8_t *, size_t, uint64_t length, uint64_t decoder, uint64_t *low, uint64_t *range,
                    uint64_t *pos, uint64_t *end, uint64_t *hold, uint64_t *pending, uint64_t *overread);
bool vive_rac_refill(uint64_t input, uint64_t available, uint64_t low, uint64_t range, uint64_t *l, uint64_t *r, uint64_t *used, uint64_t *over);
bool vive_rac_get(uint64_t input, uint64_t available, uint64_t low, uint64_t range, uint64_t p, uint64_t zero, uint64_t one,
                  uint64_t *l, uint64_t *r, uint64_t *used, uint64_t *over, uint64_t *model, uint64_t *bit);
bool vive_rac_write_bytes(uint8_t *, size_t, uint64_t leading, uint64_t repeated);
bool vive_rac_renorm(uint64_t output, uint64_t low, uint64_t range, uint64_t hold, uint64_t count,
                     uint64_t *l, uint64_t *r, uint64_t *h, uint64_t *n, uint64_t *used);
bool vive_rac_put(uint64_t output, uint64_t low, uint64_t range, uint64_t hold, uint64_t count, uint64_t p,
                  uint64_t bit, uint64_t zero, uint64_t one, uint64_t *l, uint64_t *r, uint64_t *h,
                  uint64_t *n, uint64_t *used, uint64_t *model);
bool vive_rac_finish(uint64_t output, uint64_t low, uint64_t range, uint64_t hold, uint64_t count, uint64_t version,
                     uint64_t *l, uint64_t *r, uint64_t *h, uint64_t *n, uint64_t *used);
bool vive_rac_count(uint64_t written, uint64_t hold, uint64_t count, uint64_t range, uint64_t *bits);
#endif
#endif
