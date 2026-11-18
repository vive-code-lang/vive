// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "vive_guarded.h"
#include "vive_sum_pairs.h"
#include "vive_dynamic.h"
#include "vive_stored.h"
#include "vive_observe_status.h"
#include "vive_inspect.h"
#include "vive_after_edit.h"
#include "vive_cached.h"
#include <assert.h>

static bool inspect(const struct batch *root, const struct batch *alternate, size_t row, uint64_t *out) {
    const uint8_t needle[] = {'a', 0, 'c'};
    return vive_inspect(root, alternate, alternate != NULL, needle, sizeof needle, row, out);
}

static void inspect_batch(void) {
    struct sample rows[] = {
        {.name = {'a', 0, 'b'}, .values = {.ready = true}},
        {.hits = 300, .name = {'a', 0, 'c'}, .values = {.ready = true, .amount = 17}}
    };
    struct batch full = {.active = {.size = 2, .data = rows}};
    struct batch first = {.active = {.size = 1, .data = rows}};
    assert(inspect(&full, NULL, 1, &full.observed) && full.observed == 317);
    assert(inspect(&first, &full, 1, &first.observed) && first.observed == 317);
    assert(!inspect(&full, &first, 1, &full.observed));
    assert(!inspect(&full, NULL, 0, &full.observed));
    assert(full.observed == 317);

    assert(!inspect(&full, NULL, 1, &rows[0].values.amount));
    assert(rows[0].values.amount == 0);
    uint64_t result = 9;
    struct batch invalid = {.active = {.size = 2}};
    assert(!inspect(NULL, &full, 1, &result));
    assert(!inspect(&invalid, &full, 1, &result));
    invalid.active.size = SIZE_MAX / sizeof *rows + 1;
    invalid.active.data = rows;
    assert(!inspect(&invalid, &full, 1, &result));
    assert(result == 9);
}

static struct batch edited;
static const struct sample before[] = {{.hits = 6}, {.hits = 8}};
static const struct sample after[] = {{.hits = 15}, {.hits = 27}};
static uint64_t cached_key;

bool replace_rows(uint64_t mode) {
    edited.active.data = after;
    edited.active.size = (mode & 1) ? 2 : 1;
    return (mode & 2) != 0;
}

bool touch_cache(uint64_t key) {
    cached_key = key;
    return true;
}

static void inspect_callbacks(void) {
    for (uint64_t mode = 0; mode < 4; mode++) {
        uint64_t result = 99;
        edited.active.data = before;
        edited.active.size = 2;
        assert(vive_after_edit(&edited, 1, mode, &result) == (bool)(mode & 1));
        assert(result == ((mode & 1) ? 27 : 99));
    }
    uint64_t result = 0;
    assert(vive_cached(&edited, 1, &result) && cached_key == 1 && result == 27);
}

int main(void) {
    inspect_callbacks();
    inspect_batch();
    struct vv_host_Point rows[] = {{.field_value = 9}, {.field_value = 41}};
    uint64_t result = 123;
    struct vive_observe_status_result from_refusal = vive_observe_status(0);
    struct vive_observe_status_result from_success = vive_observe_status(8);
    assert(from_refusal.ok && from_refusal.out_result == 7);
    assert(from_success.ok && from_success.out_result == 17);
    assert(vive_guarded(rows, 2, 1, &result) && result == 42);
    assert(vive_dynamic(rows, 2, 1, &result) && result == 41);
    assert(vive_stored(rows, &result) && result == 9);
    assert(!vive_guarded(rows, 2, 2, &result));
    assert(!vive_dynamic(rows, 2, UINT64_MAX, &result));
    assert(!vive_guarded(NULL, 0, 0, &result));
    assert(!vive_dynamic(NULL, 1, 0, &result));
    assert(!vive_stored(NULL, &result));
    assert(!vive_dynamic(rows, 2, 0, &rows[1].field_value));
    assert(result == 9 && rows[1].field_value == 41);

    struct vv_host_Point pairs[19];
    for (size_t i = 0; i < 19; ++i) pairs[i].field_value = i + 1;
    assert(vive_sum_pairs(NULL, 0, 5, &result) && result == 0);
    assert(vive_sum_pairs(pairs, 19, 8, &result) && result == 136);
    assert(vive_sum_pairs(pairs, 19, UINT64_MAX, &result) && result == 171);
}
