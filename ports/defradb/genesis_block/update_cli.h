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

static int digit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static bool parse_frame(const char *hex_frame, struct previous *out) {
    size_t chars = strlen(hex_frame);
    if (!chars || chars % 2 || chars / 2 > sizeof out->frame) return false;
    out->size = chars / 2;
    for (size_t i = 0; i < out->size; ++i) {
        int hi = digit(hex_frame[2 * i]), lo = digit(hex_frame[2 * i + 1]);
        if (hi < 0 || lo < 0) return false;
        out->frame[i] = (uint8_t)(16 * hi + lo);
    }
    return true;
}

static bool parse_priority(const char *priority, uint64_t *out) {
    if (*priority < '0' || *priority > '9') return false;
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(priority, &end, 10);
    if (errno || *end || value > UINT64_MAX) return false;
    *out = value;
    return true;
}

static bool parse_previous(const char *hex_frame, const char *priority, struct previous *out) {
    return parse_frame(hex_frame, out) && parse_priority(priority, &out->priority);
}

// The caller supplies an existing DocID in the same spelling used by the genesis command.
static bool docid_text(const char *id) {
    if (strlen(id) != 40 || strncmp(id, "bae-", 4)) return false;
    for (size_t i = 4; i < 40; ++i) {
        if (i == 12 || i == 17 || i == 22 || i == 27) {
            if (id[i] != '-') return false;
        } else if (!((id[i] >= '0' && id[i] <= '9') || (id[i] >= 'a' && id[i] <= 'f'))) {
            return false;
        }
    }
    return true;
}

#endif
