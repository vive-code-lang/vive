/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "cursor.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>

_Static_assert(sizeof(uintptr_t) == sizeof(uint64_t), "64-bit handle transport");
static const uint64_t SENTINEL = UINT64_C(0x5a5a1234fedc9876);
static unsigned opened, reads, eofs, closed;

static uint64_t open_cursor(uint64_t start, uint64_t count) {
    uint64_t handle = 0;
    assert(rf_cursor_open(start, count, &handle));
    assert(handle != 0);
    ++opened;
    return handle;
}

static void read_word(uint64_t handle, uint64_t expected) {
    uint64_t value = SENTINEL;
    assert(rf_cursor_next(handle, &value));
    assert(value == expected);
    ++reads;
}

static void read_eof(uint64_t handle) {
    uint64_t value = SENTINEL;
    uint64_t live = rf_cursor_live_for_test();
    assert(!rf_cursor_next(handle, &value));
    assert(value == SENTINEL);
    assert(rf_cursor_live_for_test() == live);
    ++eofs;
}

static void close_cursor(uint64_t handle) {
    assert(rf_cursor_close(handle));
    ++closed;
}

int main(void) {
    assert(rf_cursor_live_for_test() == 0);
    uint64_t a = open_cursor(UINT64_MAX - 1, 4);
    uint64_t b = open_cursor(40, 3);
    assert(a != b && rf_cursor_live_for_test() == 2);
    read_word(a, UINT64_MAX - 1); read_word(b, 40);
    read_word(a, UINT64_MAX); read_word(b, 41);
    read_word(a, 0); read_word(a, 1);
    read_eof(a);
    close_cursor(a);
    assert(rf_cursor_live_for_test() == 1);
    read_word(b, 42); read_eof(b); read_eof(b);
    close_cursor(b);
    assert(rf_cursor_live_for_test() == 0);
    uint64_t empty = open_cursor(7, 0);
    read_eof(empty); close_cursor(empty);
    assert(rf_cursor_live_for_test() == 0);
    printf("{\"status\":\"passed\",\"opened\":%u,\"value_reads\":%u,"
           "\"eof_reads\":%u,\"closed\":%u,\"final_live\":%" PRIu64 "}\n",
           opened, reads, eofs, closed, rf_cursor_live_for_test());
}
