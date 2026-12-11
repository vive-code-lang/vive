#include <assert.h>
#include "vive_twice.providers.h"
#include "vive_twice.abi.h"
#include "vive_advance.abi.h"
#include "vive_revise.abi.h"
#include "vive_revise.providers.h"
#include "vive_observe.abi.h"
#include "vive_observe.providers.h"
#include "vive_split.abi.h"
#include "vive_at_row.abi.h"
#include "vive_split.providers.h"

static uintptr_t previous;
static unsigned calls;

bool make_window(int16_t seed, vv_obj_Window *out) {
    out->field_bias = seed;
    out->field_coefficients.data[0] = 100;
    out->field_coefficients.data[1] = -2;
    return seed != 0;
}

bool scan_window(const vv_obj_Window *p, const int16_t *data, size_t n, uint8_t i, int32_t *result) {
    assert((uintptr_t)p % 32 == 0);
    if (calls++ == 1) assert(previous == (uintptr_t)p);
    previous = (uintptr_t)p;
    *result = 999;
    if (i >= n) return false;
    *result = p->field_bias + p->field_coefficients.data[1] * data[i];
    return true;
}

bool adjust_window(vv_obj_Window *p, uint64_t *tick, uint64_t accept, uint64_t *sample) {
    ++p->field_bias;
    *tick += 2;
    *sample = 5;
    return accept != 0;
}

static vv_obj_Window windows[3];

bool publish_windows(vv_obj_Window *items, size_t count, uint64_t accept, int16_t step, uint64_t *out) {
    assert(count ? (count == 2 && items == &windows[1]) : items == NULL);
    for (size_t i = 0; i < count; ++i) items[i].field_bias += step;
    *out = count;
    return accept != 0;
}

static vv_obj_Row row;

bool inspect_fields(const uint32_t *items, size_t count, const uint8_t *flags, size_t n,
                    const int64_t *offsets, size_t width) {
    return items == row.field_items.data && count == 2 && items[1] == UINT32_MAX &&
           flags == row.field_flags.data && n == 3 && flags[2] == 255 &&
           offsets == row.field_offsets.data && width == 4 && offsets[3] == -7;
}

bool inspect_offsets(const int64_t *left, size_t n, const int64_t *right, size_t m) {
    assert(left == row.field_offsets.data && n == 2 && right == left + 2 && m == 2);
    return right[1] == -7;
}

int main(void) {
    row.field_items.data[1] = UINT32_MAX;
    row.field_flags.data[2] = 255;
    row.field_offsets.data[3] = -7;
    uint64_t matched;
    assert(vive_at_row(&row, 1, 0, 2));
    assert(!vive_at_row(&row, 1, 1, 2));
    assert(vive_split(row.field_offsets.data, 4, 2, &matched) && matched);
    assert(vive_split(row.field_offsets.data, 4, UINT64_MAX, &matched) && !matched);
    assert(vive_observe(&row, &matched) && matched);
    row.field_flags.data[2] = 0;
    assert(vive_observe(&row, &matched) && !matched);
    vv_obj_Window window = {0};
    uint64_t out = 42;
    assert(!vive_advance(&window, 0, &out) && window.field_bias == 1 && out == 42);
    assert(vive_advance(&window, 1, &out) && window.field_bias == 2 && out == 11);
    for (size_t i = 0; i < 3; ++i) windows[i].field_bias = 0;
    assert(!vive_revise(windows, 3, 1, 2, 0, &out) && out == 11);
    assert(windows[1].field_bias == 1 && windows[2].field_bias == 1);
    assert(!vive_revise(windows, 3, 1, UINT64_MAX, 1, &out) && out == 11);
    assert(vive_revise(windows, 3, 1, 2, 1, &out) && out == 2);
    assert(windows[0].field_bias == 0 && windows[1].field_bias == 2 && windows[2].field_bias == 2);
    assert(vive_revise(windows, 3, 3, 0, 1, &out) && out == 0);
    int16_t data[] = {1, -8};
    int32_t sum = 71;
    assert(vive_twice(-3, data, 2, 1, &sum) && sum == 26 && calls == 2);
    assert(!vive_twice(1, data, 2, 2, &sum) && sum == 26 && calls == 3);
    assert(!vive_twice(0, data, 2, 1, &sum) && sum == 26 && calls == 3);
}
