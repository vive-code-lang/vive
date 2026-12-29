/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char tape[16];
static unsigned cursor;
static void *owner;

/* Reject an extra, skipped or wrong-kind decision at the call boundary. */
static char take_decision(const char *choices) {
    char next = tape[cursor++];
    if (!next || !strchr(choices, next)) exit(3);
    return next;
}

static void *acquire(size_t bytes) {
    if (owner || bytes != 2 * sizeof(uint64_t)) exit(4);
    if (take_decision("ad") == 'a') owner = malloc(bytes);
    printf("[\"allocate\",%zu,%d]\n", bytes, owner != NULL);
    return owner;
}

static void release(void *ptr) {
    if (!ptr) return;
    if (ptr != owner) exit(4);
    free(ptr);
    owner = NULL;
    puts("[\"release\"]");
}

#define VV_MALLOC acquire
#define VV_FREE release
#include "sender.c"

bool replay_checkpoint(uint64_t stage) {
    bool proceed = take_decision("gc") == 'g';
    printf("[\"checkpoint\",%" PRIu64 ",%d]\n", stage, proceed);
    return proceed;
}

bool replay_offer(uint8_t *dst, size_t size, uint64_t value, uint64_t *count, uint64_t *reason) {
    if (size != 1 && size != 2) exit(5);
    char action = take_decision(size == 2 ? "wsri" : "wri");
    unsigned error = action == 'r' ? 2 : action == 'i' ? 3 : 0;
    size_t written = error ? 0 : action == 's' ? 1 : size;
    for (size_t i = 0; i < written; ++i) dst[i] = (uint8_t)(value >> (8 * i));
    printf("[\"write\",%" PRIu64 ",%zu,%zu,%u]\n", value, size, written, error);
    if (error) *reason = error;
    else *count = written;
    return !error;
}

bool replay_finish(uint64_t status) {
    bool ok = take_decision("fx") == 'f';
    printf("[\"finish\",%" PRIu64 ",%d]\n", status, ok);
    return ok;
}

int main(void) {
    uint64_t left, right, first, out;
    uint8_t dst[4];
    unsigned fill;
    if (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %u %15s",
              &left, &right, &first, &out, &fill, tape) != 6) return 2;
    memset(dst, fill, sizeof dst);
    bool ok = vive_deliver(dst, sizeof dst, left, right, first, &out);
    printf("{\"ok\":%d,\"out\":%" PRIu64 ",\"bytes\":[%u,%u,%u,%u],\"live\":%d}\n",
           ok, out, (unsigned)dst[0], (unsigned)dst[1], (unsigned)dst[2], (unsigned)dst[3], owner != NULL);
    return tape[cursor] ? 6 : 0;
}
