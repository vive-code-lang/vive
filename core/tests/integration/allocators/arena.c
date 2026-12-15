/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_buffers.h"
#include "vive_inspect.providers.h"
#include "vive_inspect.abi.h"
#include "vive_hidden.abi.h"
#include "vive_plain.abi.h"
#include "vive_chain.abi.h"
#include "vive_indexed_rows.abi.h"
#include "vive_growth.abi.h"
#include "vive_put.abi.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

static size_t live, budget, refuse_at;

void *pool_alloc(size_t bytes, size_t alignment) {
    assert(bytes && alignment == 64);
    if (refuse_at && !--refuse_at) return NULL;
    if (live == budget || bytes > SIZE_MAX - (alignment - 1)) return NULL;
    size_t padded = (bytes + alignment - 1) & ~(alignment - 1);
    void *block = aligned_alloc(alignment, padded);
    if (block) {
        ++live;
        memset(block, 0xa5, bytes);
    }
    return block;
}

void pool_free(void *block) {
    assert(block && live);
    --live;
    free(block);
}

int main(void) {
    vv_buffer bytes;
    assert(vv_buffer_init(&bytes, 128, 1));
    assert((uintptr_t)bytes.data % 64 == 0);
    ((uint8_t *)bytes.data)[bytes.len++] = 42;
    assert(vv_buffer_reserve(&bytes, 129, 1) && ((uint8_t *)bytes.data)[0] == 42);
    vv_buffer_free(&bytes);

    assert(vv_buffer_zeroed(&bytes, 128, 1));
    assert(bytes.len == 128 && (uintptr_t)bytes.data % 64 == 0);
    for (size_t i = 0; i < bytes.len; ++i) assert(((uint8_t *)bytes.data)[i] == 0);
    vv_buffer_free(&bytes);

    vv_owner words;
    assert(vv_owner_new(&words, 16));
    assert((uintptr_t)words.data % 64 == 0 && words.data[15] == 0);
    vv_owner_drop(&words);

    uint64_t n = 99;
    assert(!vive_hidden(1, &n) && n == 99);
    assert(vive_plain(1, &n) && n == 1);
    for (budget = 0; budget < 4; ++budget) {
        n = 99;
        assert(vive_inspect(42, &n) == (budget >= 2));
        assert(n == (budget < 2 ? 99 : budget == 2 ? 49 : 50));
        assert(!live);
    }
    assert(vive_chain(6, &n) && n == 2 && !live);
    assert(vive_hidden(7, &n) && n == 7 && !live);

    vv_slot_state state = {0};
    assert(vive_put(&state, 3, 1, &n) && n == 1);
    assert(!vive_put(&state, 3, 1, &n) && n == 1);
    assert(vive_put(&state, 9, 8, &n) && n == 2 && live == 1);
    vv_slot_state_dispose(&state);
    assert(!live);

    budget = 2;
    assert(vive_indexed_rows(&n) && n == 18 && !live);
    refuse_at = 2;
    assert(vive_indexed_rows(&n) && n == 2 && !live);

    uint64_t left = 0;
    assert(vive_growth(&left, &n) && !left && n == 1 && !live);
    left = 3;
    assert(vive_growth(&left, &n) && !left && n == 8 && !live);
    left = UINT64_MAX;
    refuse_at = 3;
    assert(!vive_growth(&left, &n) && left == UINT64_MAX - 2 && n == 8 && !live);
}
