/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_DISC_EXPORTS_H
#define VIVE_DISC_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool DVDPayload(const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *);
typedef bool BlurayPayload(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
DVDPayload vive_dvd_decode, vive_dvd_encode;
BlurayPayload vive_bluray_decode, vive_bluray_encode;
#endif
