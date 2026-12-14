#include "exports.h"
#include <assert.h>

static char *write_key(const void *item, char *out) {
    *out = (char)*(const uint64_t *)item;
    return out + 1;
}

#ifdef __cplusplus
extern "C"
#endif
vv_obj_Item revise(vv_obj_Item item, uint64_t *extra) {
    *extra = item.field_stamp;
    item.field_stamp += item.field_tag;
    item.field_tag = 9;
    return item;
}

static vv_obj_Items table;
static void mark(void) {
    vv_obj_22_array_3c_Item_2c_2_3e_ *rows = &table.field_rows;
    rows->data[1].field_stamp = 42;
}

int main(void) {
    uint64_t stamp;
    assert(vive_refresh_item(&table, 1, (uintptr_t)mark, &stamp));
    assert(stamp == 42 && table.field_rows.data[1].field_stamp == stamp);
    vv_obj_Item original = {3, UINT64_C(1) << 48}, revised = {8, 19};
    uint64_t extra = 41;
    assert(!vive_visit_item(0, original, &revised, &extra));
    assert(revised.field_tag == 8 && revised.field_stamp == 19 && extra == 41);
    assert(vive_visit_item((uintptr_t)revise, original, &revised, &extra));
    assert(revised.field_tag == 9 && revised.field_stamp == original.field_stamp + 3);
    assert(extra == original.field_stamp);
    Key observed = {40};
    uint64_t action;
    assert(vive_on_key(&action));
    ((Action)(uintptr_t)action)(&observed);
    assert(vive_send_key((uintptr_t)&observed, action));
    assert(observed.code == 42);

    Key entry = {9};
    Cursor selected = {&entry};
    uint64_t code = 23, version = 19, stride = 41, alignment = 0;
    assert(!vive_current(0, &code, &version, &stride, &alignment));
    assert(code == 23 && version == 19 && stride == 41 && !alignment);
    assert(vive_current((uintptr_t)&selected, &code, &version, &stride, &alignment));
    assert(code == 9 && version == 0 && stride == sizeof(Key) && alignment == alignof(Key));
    selected.key = NULL;
    assert((vive_current)((uintptr_t)&selected, &code, &version, &stride, &alignment) && code == 2);

    uint8_t key = 1;
    uint64_t out = 91;
    assert(!vive_lookup(NULL, 0, 0, &out) && out == 91);
    uintptr_t find = (uintptr_t)key_at, emit = (uintptr_t)write_key;
    uint8_t bytes[2] = {0, 0};
    assert(!vive_copy_key(0, emit, &key, 1, bytes, 1, &out) && out == 91);
    assert(!vive_copy_key(find, emit, NULL, 0, bytes, 1, &out) && !bytes[0]);
    assert(!vive_copy_key(find, emit, &key, 1, bytes, 2, &out) && bytes[0] == 1 && out == 91);
    assert((vive_copy_key)(find, emit, &key, 1, bytes + 1, 1, &out) && bytes[1] == 1 && out == 1);
    assert(vive_missing(NULL, 0, &out) && out == 1);
    assert(!vive_lookup(&key, 1, 0, &out) && out == 1);
    key = 2;
    assert(!(vive_lookup)(&key, 1, 2, &out) && out == 1);
    assert(vive_reset(&key, 1) && key == 0);
    assert(vive_lookup(&key, 1, 0, &out) && out == 0);
    const uint64_t payload = UINT64_C(0xfff8000000000035);
    assert(vive_echo(payload, &out) && out == payload);
    assert((vive_echo)(UINT64_C(1) << 63, &out) && out == (UINT64_C(1) << 63));
    const uint8_t src[] = {2, 67, 68};
    uint8_t dst[2] = {0, 0};
    int32_t status;
    uint64_t written, used;
    assert(vive_unpack(dst, 1, src, 3, &status, &written, &used));
    assert(status == -1 && written == 1 && used == 2 && dst[0] == 67 && !dst[1]);
    assert((vive_unpack)(dst, 2, src, 3, &status, &written, &used));
    assert(!status && written == 2 && used == 3 && dst[1] == 68);

    for (unsigned indirect = 0; indirect < 2; ++indirect) {
        uintptr_t rank = indirect ? (uintptr_t)rank_key : 0;
        int64_t delta;
        uint64_t half;
        assert(vive_rank(rank, src, 3, 5, &out, &delta, &used, &half));
        assert(out && ((const Key *)(uintptr_t)out)->code == 2);
        uint64_t address = out;
        /* On a miss the provider writes zeros before returning NULL. */
        assert(!(vive_rank)(rank, src + 1, 2, 5, &out, &delta, &used, &half));
        assert(out == address && delta == -3 && used == 1);
        assert(half == UINT64_C(0xbff8000000000000)); /* -1.5 */
    }

    Key entries[] = {{0}, {1}};
    assert(vive_selected_key((uintptr_t)entries, &out) && out == (uintptr_t)entries);
    assert(!vive_selected_key(0, &out) && out == (uintptr_t)entries);
    uint64_t cursor = (uintptr_t)entries, label = 1;
    int64_t left = 2;
    assert(vive_step(left, cursor, &left, &cursor, &out, &label));
    assert(left == 1 && cursor == (uintptr_t)(entries + 1) && out == (uintptr_t)entries && !label);
    assert((vive_step)(left, cursor, &left, &cursor, &out, &label));
    assert(label && *(const char *)(uintptr_t)label == 'm');
    uint64_t saved = label;
    assert(!vive_step(left, cursor, &left, &cursor, &out, &label));
    assert(left == 0 && cursor == (uintptr_t)(entries + 2) && out == (uintptr_t)(entries + 1) && label == saved);
}
