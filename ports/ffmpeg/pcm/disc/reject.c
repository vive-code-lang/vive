/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Link this fixture in place of the checked archive to observe callback failure. */
#include "disc_exports.h"
#include <stdio.h>

#define REJECT_DVD(name) \
    bool name(const uint8_t *src, size_t in, uint8_t *dst, size_t out, \
              uint64_t bits, uint64_t ch, uint64_t big, uint64_t *written) \
    { fprintf(stderr, "REFUSE %s\n", #name); return false; }
#define REJECT_BD(name) \
    bool name(const uint8_t *src, size_t in, uint8_t *dst, size_t out, \
              uint64_t bits, uint64_t ch, uint64_t layout, uint64_t big, uint64_t *written) \
    { fprintf(stderr, "REFUSE %s\n", #name); return false; }

REJECT_DVD(vive_dvd_encode)
REJECT_DVD(vive_dvd_decode)
REJECT_BD(vive_bluray_encode)
REJECT_BD(vive_bluray_decode)
