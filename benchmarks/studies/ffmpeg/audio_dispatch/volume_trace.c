/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Link this observer only into the separate admission/call-count client. */
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

extern bool __real_vive_volume_s16le(uint8_t *, size_t, uint64_t, uint64_t *);
static uint64_t calls, accepted_bytes, refused;

bool __wrap_vive_volume_s16le(uint8_t *plane, size_t len, uint64_t gain, uint64_t *written) {
    ++calls;
    bool ok = __real_vive_volume_s16le(plane, len, gain, written);
    if (ok) accepted_bytes += *written; else ++refused;
    return ok;
}

__attribute__((destructor)) static void report_volume(void) {
    fprintf(stderr, "VIVE_VOLUME %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", calls, accepted_bytes, refused);
}
