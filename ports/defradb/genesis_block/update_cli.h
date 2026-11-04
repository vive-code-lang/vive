// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_UPDATE_CLI_H
#define VIVE_DEFRADB_UPDATE_CLI_H
#include "cli.h"

// Four u64 headers and the 64-byte digest bound cover an accepted CID view.
struct previous {
    uint8_t frame[104];
    size_t size;
    uint64_t priority;
};

static bool parse_frame(const char *hex, struct previous *out) {
    uint64_t size;
    if (!vive_hex_decode((const uint8_t *)hex, strlen(hex), out->frame, sizeof out->frame, &size) || !size)
        return false;
    out->size = size;
    return true;
}

static bool parse_previous(const char *hex, const char *priority, struct previous *out) {
    return parse_frame(hex, out) &&
           vive_ascii_decimal((const uint8_t *)priority, strlen(priority), UINT64_MAX, &out->priority);
}

static bool docid_text(const char *id) {
    return vive_docid_text_valid((const uint8_t *)id, strlen(id));
}

#endif
