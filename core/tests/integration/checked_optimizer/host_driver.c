// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _DEFAULT_SOURCE
#include "vive_core.h"
#include "bare_field.inc"
#include "vive_observe_field.h"
#include <sys/mman.h>
#include <unistd.h>
#include "vive_guarded.h"
#include "vive_sum_pairs.h"
#include "vive_dynamic.h"
#include "vive_stored.h"
#include "vive_observe_status.h"
#include "vive_lookup_at.h"
#include "vive_lookup.h"
#include "vive_denied.h"
#include "vive_cells.h"
#include "vive_inspect.h"
#include "vive_after_edit.h"
#include "vive_cached.h"
#include <assert.h>
#include <string.h>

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

static void check_field_reuse(void) {
    vv_obj_FieldPair pair = {.field_ready = 2, .field_observed = UINT64_MAX};
    uint8_t separate[] = {21, 35};
    assert(vive_observe_field(separate, 2, &pair, 2));
    assert(separate[0] == 0 && separate[1] == 0);

    // The first store changes the field tested by the second iteration.
    uint8_t *overlap = (uint8_t *)&pair.field_observed;
    assert(!vive_observe_field(overlap, 2, &pair, 2));
    assert(pair.field_observed == UINT64_MAX);
    assert(bare_observe_field((vv_mutbytes){overlap, 2}, &pair, 2));
    assert(overlap[0] == 0 && overlap[1] == 1);

    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *p = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    assert(p != MAP_FAILED && mprotect(p + page, page, PROT_NONE) == 0);
    assert(vive_observe_field(separate, 2, (const void *)(p + page), 0));
    const void *inactive = p + page - offsetof(vv_obj_FieldPair, field_observed);
    assert(vive_observe_field(separate, 2, inactive, 2));
    munmap(p, 2 * page);
}

static void check_cell_stores(void) {
    uint8_t bytes[16];
    vv_mutbytes dst = {bytes, sizeof bytes};
    vv_bytes pattern = {(const uint8_t *)"abcdefgh", 8};
    assert(bare_fill_cells(&dst, pattern, 2));
    assert(memcmp(bytes, "abcdefghabcdefgh", 16) == 0);

    vv_mutbytes partial = {bytes, 15};
    pattern.data = (const uint8_t *)"12345678";
    assert(!bare_fill_cells(&partial, pattern, 2));
    assert(memcmp(bytes, "12345678abcdefgh", 16) == 0);

    // The first cell replaces the descriptor's pointer. The second lands in bytes.
    union { vv_mutbytes view; uint8_t room[16]; } self;
    self.view = (vv_mutbytes){self.room, sizeof self.room};
    pattern.data = (const uint8_t *)&dst;
    assert(bare_fill_cells(&self.view, pattern, 2));
    assert(self.view.data == bytes && memcmp(bytes + 8, &dst, 8) == 0);

    // Replacing the source pointer changes the second cell of a copy.
    union { vv_bytes view; uint8_t room[16]; } src;
    const uint8_t zeros[16] = {0};
    vv_bytes replacement = {zeros, sizeof zeros};
    src.view = (vv_bytes){(const uint8_t *)&replacement, sizeof replacement};
    dst = (vv_mutbytes){src.room, sizeof src.room};
    assert(bare_copy_cells(&dst, &src.view, 2));
    assert(src.view.data == zeros && src.view.len == 0);

    // The first store shrinks the destination. The second must refuse.
    union { vv_mutbytes view; uint8_t room[24]; } short_view;
    memset(short_view.room, 0x42, sizeof short_view.room);
    short_view.view = (vv_mutbytes){short_view.room + offsetof(vv_mutbytes, len), 16};
    assert(!bare_fill_cells(&short_view.view, replacement, 2));
    assert(short_view.view.len == 0 && short_view.room[16] == 0x42);

    const uint64_t input[2] = {UINT64_MAX, 7};
    vv_bytes wraps = {(const uint8_t *)input, sizeof input};
    short_view.view.len = 16;
    assert(!bare_increment_cells(&short_view.view, &wraps, 2));
    assert(short_view.view.len == 0 && short_view.room[16] == 0x42);
}

int main(void) {
    const vv_obj_FieldPair pair = {.field_observed = 31};
    const uint8_t bytes[] = {3, 0, 255};
    struct vive_lookup_at_result r = vive_lookup_at(bytes, 3, &pair, 1);
    assert(r.ok && !r.refused && r.out_body.data == bytes + 1 && r.out_body.len == 2);
    assert(!r.out_reason);
    r = vive_lookup_at(bytes, 3, &pair, 4);
    assert(!r.ok && r.refused && r.out_reason == &pair.field_observed);
    assert(!r.out_body.len);
    r = vive_lookup_at(NULL, 3, &pair, 4);
    assert(!r.ok && !r.refused && !r.out_reason);

    struct vv_host_Source source = {.field_ready = false, .field_count = 9};
    struct vive_lookup_result item = vive_lookup(&source);
    uint64_t denied = 0;
    assert(item.refused && !item.ok && !item.out_value.ready);
    assert(vive_denied(&item.out_reason, &denied) && denied == 1);
    assert(!item.out_reason.ready);
    source.field_ready = true;
    item = vive_lookup(&source);
    assert(item.ok && !item.refused && item.out_value.ready);
    assert(!vive_denied(&item.out_reason, &denied));

    vv_obj_Cell cells[2] = {0};
    vv_mutbytes picked;
    assert(vive_cells(cells, 2, 1, 2, &picked));
    assert(picked.data == (uint8_t *)&cells[1] && picked.len == 1);
    assert(cells[0].field_ready && cells[0].field_score == 258);

    check_field_reuse();
    check_cell_stores();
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
