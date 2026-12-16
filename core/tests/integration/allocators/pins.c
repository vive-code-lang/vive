/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "pins.h"
#include <assert.h>
#include <stdlib.h>

static size_t refs[2];
static unsigned last;

bool retain_page(uint64_t page) {
    if (page >= 2 || (page == 1 && refs[page])) return false;
    ++refs[page];
    return true;
}

void release_page(uint64_t page) {
    assert(refs[page]);
    --refs[page];
    last = (unsigned)page;
}

static uint64_t base, length;
void edit_columns(uint32_t *keys, uint16_t *flags);

bool map_page(uint64_t *address, uint64_t *extent) {
    assert(refs[1] == 1);
    *address = base;
    *extent = length;
    return true;
}

static bool paint(uint64_t address, uint64_t extent, bool write) {
    base = address;
    length = extent;
    last = 0;
    uint64_t result = 99;
    bool ok = vive_paint_page(write, &result);
    assert(last == 1 && !refs[1] && result == (ok ? extent : 99));
    return ok;
}

int main(void) {
    uint64_t dispose = 0, row_count = 0, field = 0;
    void *row = malloc(sizeof(vv_obj_PageRow));
    assert(vive_place_row((uintptr_t)row, &dispose));
    ((void (*)(void *))(uintptr_t)dispose)(row);
    free(row);
    dispose = 0;

    uint64_t size, alignment;
    assert(vive_window_layout(&size, &alignment) && size && alignment);
    void *window = malloc(size);
    assert(window && !((uintptr_t)window % alignment));
    assert(!vive_build_window(0, 0, &dispose) && !last && !dispose);
    assert(!vive_build_window((uintptr_t)window, 0, &dispose) && last == 1 && !refs[1] && !dispose);
    last = 0;
    assert(!vive_build_window((uintptr_t)window, 1, &dispose) && last == 1 && !refs[1] && !dispose);
    assert(vive_build_window((uintptr_t)window, 35, &dispose) && refs[1] == 1);
    assert(vive_read_window((uintptr_t)window, &row_count, &field) && row_count == 35);
    ((void (*)(void *))(uintptr_t)dispose)(window);
    dispose = 0;
    assert(!vive_publish_window(0, &dispose) && !refs[1] && !dispose);
    assert(!vive_publish_window((uintptr_t)window + 1, &dispose) && !refs[1] && !dispose);
    assert(vive_publish_window((uintptr_t)window, &dispose) && refs[1] == 1);
    assert(vive_read_window((uintptr_t)window, &row_count, &field) && row_count == 27);
    assert(field > (uintptr_t)window && field <= (uintptr_t)window + size - sizeof(uint64_t));
    assert(!vive_read_window(0, &row_count, &field) && row_count == 27);
    assert(vive_note_window((uintptr_t)window, 1) && refs[0] == 1 && !refs[1]);
    assert(!vive_note_window((uintptr_t)window, 0) && refs[0] == 1);
    assert(vive_read_window((uintptr_t)window, &row_count, &field) && row_count == 0);
    assert(!vive_note_window((uintptr_t)window, 2) && !refs[0]);
    assert(!vive_read_window((uintptr_t)window, &row_count, &field));
    ((void (*)(void *))(uintptr_t)dispose)(window);
    assert(!refs[0] && !refs[1]);
    free(window);
    uint8_t input[] = {19};
    assert(vive_byte_location(input, 0, &field) && field == (uintptr_t)input);

    uint32_t cells[3] = {0, 0, 42};
    uintptr_t base_addr = (uintptr_t)cells;
    assert(paint(0, 0, false));
    assert(!paint(0, 8, false));
    assert(!paint(UINT64_MAX - 3, 8, false));
    assert(paint(base_addr + 1, 8, false));
    assert(!paint(base_addr + 1, 8, true));
    assert(!paint(base_addr, 7, true));
    assert(cells[0] == 0 && cells[1] == 0 && cells[2] == 42);
    assert(paint(base_addr, 8, true));
    assert(cells[0] == 17 && cells[1] == 31 && cells[2] == 42);

    struct { uint32_t keys[2]; uint16_t flags[2]; } book = {0};
    base = (uintptr_t)&book;
    length = sizeof(book) - 1;
    assert(!vive_mark_book(2) && !refs[1] && !book.keys[0]);
    ++length;
    assert(vive_mark_book(2) && !refs[1] && book.keys[0] == 23 && book.flags[1] == 51);
    edit_columns(book.keys, book.flags);
    assert(!refs[1] && book.keys[1] == 71 && book.flags[0] == 82);
    vv_bytes octets = {NULL, 17}, first = {NULL, 31};
    assert(!vive_key_views(NULL, 0, &octets, &first) && octets.len == 17 && first.len == 31);
    assert(vive_key_views(book.keys, 2, &octets, &first));
    assert(octets.data == (const uint8_t *)book.keys && first.data == octets.data);
    assert(octets.len == sizeof book.keys && first.len == 1);

    vv_obj_PageRow counters[] = {{1, 21}, {2, 34}}, changed;
    base = (uintptr_t)counters;
    length = 2;
    assert(vive_increment_page(1, &changed) && changed.field_tag == 2 && changed.field_count == 35);
    assert(counters[0].field_count == 21 && counters[1].field_count == 35 && !refs[1]);
    ++base;
    assert(!vive_increment_page(0, &changed));
    --base;
    length = SIZE_MAX / sizeof(*counters) + 1;
    assert(!vive_increment_page(0, &changed) && changed.field_count == 35 && !refs[1]);

    const uint8_t byte = 51;
    const vv_bytes rows[] = {{NULL, 0}, {&byte, 1}};
    uint64_t value = 99;
    base = (uintptr_t)rows;
    length = 2;
    assert(vive_inspect_table(1, &value) && value == byte && !refs[1]);
    assert(!vive_inspect_table(0, &value) && value == byte && !refs[1]);
    /* Even a length query requires a valid outer array. */
    length = SIZE_MAX / sizeof(vv_bytes) + 1;
    assert(!vive_inspect_table(length, &value));
    length = 1;
    ++base;
    assert(!vive_inspect_table(length, &value));
    base = 0;
    assert(!vive_inspect_table(length, &value) && value == byte && !refs[1]);
    length = 0;
    assert(vive_inspect_table(0, &value) && value == 0 && !refs[1]);

    /* Only the first page allows two simultaneous pins. */
    for (unsigned mode = 0; mode < 6; ++mode) {
        uint64_t out = 73;
        assert(!vive_opened_pin(UINT64_MAX, mode, &out) && out == 73);
        assert(!refs[0] && !refs[1] && last == 1);
        assert(vive_opened_pin(0, mode, &out) && out == 1);
        assert(!refs[0] && !refs[1] && last == (mode < 4 ? 1u : 0u));
    }
    assert(vive_claim_pair(0) && !refs[0]);
    assert(!vive_claim_pair(1) && !refs[1]);
    assert(vive_pair_of(0, 1) && !refs[0] && !refs[1] && last == 0);
    assert(!vive_pair_of(1, 1) && !refs[1] && last == 1);
    assert(vive_marked_pair(0, 1) && !refs[0] && !refs[1] && last == 0);
    assert(!vive_marked_pair(1, 1) && !refs[1] && last == 1);
    assert(!vive_marked_pair(1, 0) && !refs[0] && !refs[1] && last == 1);
    /* Both consumed, only b returned, or b never acquired. */
    for (unsigned next = 0; next < 3; ++next) {
        assert(vive_transfer_pair(next) == (next == 0));
        assert(!refs[0] && !refs[1] && last == (next == 1));
    }
    const uint64_t expected[] = {7, 7, 1, 99, 0, 7};
    for (unsigned mode = 0; mode < sizeof expected / sizeof *expected; ++mode) {
        uint64_t page = 99;
        assert(vive_scoped(mode, &page) == (mode != 3));
        assert(page == expected[mode] && !refs[0] && !refs[1] && last == 0);
    }
    const uint64_t indices[] = {0, 1, 23, UINT64_MAX};
    for (size_t i = 0; i < sizeof indices / sizeof *indices; ++i) {
        uint64_t next = indices[i];
        bool ok = next != 0 && next != UINT64_MAX;
        vv_slot_state pins = {0};
        last = 0;
        assert(vive_keep_pins(&pins, next) == ok);
        assert(refs[0] == 1 && refs[1] == ok);
        assert(last == (next == 0));
        vv_slot_state_dispose(&pins);
        assert(!refs[0] && !refs[1]);
    }
    vv_slot_state jobs = {0};
    uint64_t count = 0;
    assert(vive_revise(0, &count) && count == 36);
    assert(vive_revise(1, &count) && count == 49);
    assert(vive_reread(0, &count) && count == 6);
    assert(!vive_reread(1, &count) && count == 6);
    const uint64_t numbers[] = {13, 19};
    assert(vive_measured(numbers, 2, 1, 0, &count) && count == 38);
    assert(!vive_measured(numbers, 2, 1, 1, &count) && count == 38);
    assert(!vive_measured(numbers, 2, 1, 2, &count) && count == 38);
    assert(vive_positioned(1, &count) && count == 3);
    assert(!vive_positioned(0, &count) && count == 3);
    assert(!vive_note_pin(&jobs, 0, 1) && !refs[1]);
    assert(vive_remember(&jobs, 0, 0, 7));
    assert(!vive_note_pin(&jobs, 0, 0) && !refs[1]);
    assert(vive_finish(&jobs, 0, 0, &count) && count == 101 && !refs[0]);
    assert(!vive_amend(&jobs, 0, 0) && !refs[1]);
    assert(vive_remember(&jobs, 0, 0, 13) && vive_amend(&jobs, 0, 9));
    assert(!vive_amend(&jobs, 0, 0) && !refs[0] && refs[1] == 1);
    assert(!vive_amend(&jobs, 0, 1) && refs[1] == 1);
    assert(vive_finish(&jobs, 0, 0, &count) && count == 1 && !refs[1]);
    assert(vive_remember(&jobs, 0, 1, 13) && !vive_amend(&jobs, 0, 0) && !refs[1]);
    assert(vive_update_inline(1, 7, &count) && count == 17);
    assert(vive_update_inline(1, 1, &count) && count == 1);
    assert(vive_update_inline(2, 0, &count) && count == 0);
    assert(!vive_update_inline(1, 0, &count) && !refs[0]);
    assert(vive_remember(&jobs, 0, 0, 19) && vive_remember(&jobs, 7, 0, 31));
    assert(!vive_extend_window(&jobs, 7, 0, 0));
    assert(vive_extend_window(&jobs, 7, 0, 1));
    assert(!vive_remember(&jobs, 7, 2, 0));
    assert(!vive_remember(&jobs, UINT64_MAX, 1, 0));
    assert(refs[0] == 2 && refs[1] == 0);
    assert(vive_remember(&jobs, 0, 1, 27) && refs[0] == 1 && refs[1] == 1);
    assert(vive_finish(&jobs, 7, 0, &count) && count == 69 && !refs[0]);
    vv_slot_state_dispose(&jobs);
    assert(!refs[1]);
    assert(vive_remember(&jobs, 8, 0, 45) && vive_remember(&jobs, 1, 1, 92));
    assert(!vive_finish(&jobs, 1, 1, &count) && jobs.failed);
    vv_slot_state_dispose(&jobs);
    assert(!refs[0] && !refs[1]);
    assert(vive_remember(&jobs, 9, 0, 3) && vive_remember(&jobs, 1, 1, 4));
    assert(!vive_update(&jobs, 2, 0) && !jobs.failed);
    assert(!vive_update(&jobs, 1, 1) && !jobs.failed);
    assert(vive_finish(&jobs, 1, 0, &count) && count == 1);
    assert(vive_remember(&jobs, 1, 1, 4));
    assert(!vive_update(&jobs, 1, 0) && jobs.failed);
    vv_slot_state_dispose(&jobs);
    assert(!refs[0] && !refs[1]);
    assert(vive_resize_box(7) && !refs[1]);
    assert(!vive_resize_box(0) && !refs[1]);
    assert(vive_batch(7, 3) && !vive_batch(0, 3));
    assert(!vive_batch(7, 2));
    assert(!refs[0] && !refs[1]);
    vv_slot_state roots = {0};
    assert(!vive_child(&roots) && !refs[0]);
    assert(vive_queue(&roots, 1) && refs[1] == 1);
    assert(vive_child(&roots) && refs[0] == 1);
    vv_slot_state_dispose(&roots);
    assert(!refs[0] && !refs[1]);
}
