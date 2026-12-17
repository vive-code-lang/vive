#include <assert.h>
#include <string.h>
#include "vive_core.h"
#include "vive_layered.h"
#include "vive_copy_bands.h"
#include "vive_exchange_key.h"
#include "vive_make.h"
#include "vive_reset.h"
#include "vive_sample.h"
#include "vive_lookup.h"
#include "vive_fill_prefix.h"
#include "vive_mark.h"
#include "vive_stamp_row.h"
extern bool vive_narrow_cell(uint64_t, uint64_t, uint64_t *);
extern bool vive_edit_child(uint64_t, uint64_t, uint64_t *);
extern bool vive_chain(uint64_t, uint64_t *);
extern bool vive_resident_slot(uint64_t, uint64_t *);
extern bool vive_detached(uint64_t, uint64_t *);
extern bool vive_loan_items(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_blank_samples(uint64_t, uint64_t *);
extern bool vive_mixed_samples(uint64_t, uint64_t *);
extern bool vive_repeat_sample(uint64_t, uint64_t, uint64_t *);
extern bool vive_last_sample(uint64_t, uint64_t *);
extern bool vive_resident_fields(uint64_t, uint64_t, uint64_t *);
extern bool vive_mark_sheet(uint64_t, uint64_t *);
extern bool vive_packet_page(uint64_t *, uint64_t *);
extern bool vive_row_patterns(uint64_t *, uint64_t *);
extern bool vive_descriptor_geometry(uint64_t *, uint64_t *, uint64_t *, uint64_t *);
extern bool vive_exchange_image(uint64_t, uint64_t *);
extern bool vive_images(uint64_t, uint64_t, uint64_t *);
extern bool vive_edit_buffer(uint64_t *);
extern bool vive_edit_entry(uint64_t *);
extern bool vive_nested(uint64_t, uint64_t *);
extern bool vive_reuse_tag(uint64_t, uint64_t *);
extern bool vive_advance(uint64_t, uint64_t *);
extern bool vive_selected_write(uint64_t, uint64_t *);
extern bool vive_selected_operand(uint64_t, uint64_t *);
extern bool vive_selected_shift(uint64_t, uint64_t *);
extern bool vive_selected(uint64_t, uint64_t *);
extern bool vive_replace_twice(uint64_t, uint64_t *);
extern bool vive_fan(uint64_t *);
extern bool vive_scale_rows(uint64_t, uint64_t, uint64_t *);
extern bool vive_update(uint64_t, uint64_t, uint64_t *);
extern bool vive_name_index(uint64_t *);
extern bool vive_ordered_fields(uint64_t *);
extern bool vive_assign_ids(uint64_t, uint64_t *);

typedef struct {
    _Alignas(32) uint8_t tag;
    int16_t values[3];
    uint32_t serial;
} Packet;

typedef struct {
    uint8_t left;
    Packet values[2];
    vv_slots live;
} Page;

_Static_assert(sizeof(Packet) == sizeof(vv_obj_Packet), "packet size");
_Static_assert(_Alignof(Packet) == _Alignof(vv_obj_Packet), "packet alignment");
_Static_assert(offsetof(Packet, tag) == offsetof(vv_obj_Packet, field_tag), "tag offset");
_Static_assert(offsetof(Packet, values) == offsetof(vv_obj_Packet, field_values), "values offset");
_Static_assert(offsetof(Packet, serial) == offsetof(vv_obj_Packet, field_serial), "serial offset");

extern bool vive_copied_array(uint64_t, uint64_t *);
extern bool vive_roundtrip(int16_t, int16_t *);
extern bool vive_probe(uint64_t, uint64_t *);
extern bool through_owners(uint64_t, uint64_t *);
extern bool vive_reserve(int16_t, uint64_t, int16_t *);

int main(void) {
    vv_obj_Bands bands = {0};
    int8_t first_band = 42;
    bands.field_upper.data[0] = -80;
    bands.field_upper.data[4] = 81;
    assert(!vive_copy_bands(&bands, &first_band));
    assert(first_band == 42 && bands.field_lower.data[0] == 0);
    bands.field_upper.data[4] = 80;
    assert(vive_copy_bands(&bands, &first_band));
    assert(first_band == -80 && bands.field_lower.data[4] == 80);

    vv_obj_PacketKey old_key = {.field_id = UINT16_MAX, .field_tag = -17};
    vv_obj_PacketKey new_key = {.field_id = 41, .field_tag = INT16_MIN};
    vv_obj_PacketKey prior_key, current_key;
    assert(vive_exchange_key(old_key, new_key, 0, &prior_key, &current_key));
    assert(prior_key.field_id == old_key.field_id && prior_key.field_tag == old_key.field_tag);
    assert(current_key.field_id == new_key.field_id && current_key.field_tag == new_key.field_tag);

    vv_obj_Row256 valid, invalid, before = {0}, copy = before;
    memset(&valid, 5, sizeof valid);
    memset(&invalid, 6, sizeof invalid);
    assert(!vive_layered(&invalid, &valid, 1, &copy));
    assert(!vive_layered(&valid, &invalid, 1, &copy));
    assert(memcmp(&copy, &before, sizeof copy) == 0);
    assert(vive_layered(&valid, &valid, 1, &copy));
    assert(memcmp(&copy, &valid, sizeof copy) == 0);

    uint64_t value;
    assert(vive_blank_samples(0, &value) && value == 17);
    assert(vive_blank_samples(1, &value) && value == 0);
    assert(vive_mixed_samples(71, &value) && value == 71);
    uint64_t size, alignment;
    assert(vive_packet_page(&size, &alignment));
    assert(size == sizeof(Page) && alignment == _Alignof(Page));
    vv_obj_Reading reading;
    memset(&reading, 0xab, sizeof reading);
    assert(vive_reset(&reading));
    for (size_t i = 0; i < sizeof reading; ++i) {
        bool field = i == 0 || (i >= offsetof(vv_obj_Reading, field_values) &&
                                i <= offsetof(vv_obj_Reading, field_ready));
        assert(((unsigned char *)&reading)[i] == (field ? 0 : 0xab));
    }
    uint64_t padded, restricted;
    assert(vive_row_patterns(&padded, &restricted) && padded == 1 && restricted == 0);
    uint64_t row_size, slice_size, view_align, ref_size;
    assert(vive_descriptor_geometry(&row_size, &slice_size, &view_align, &ref_size));
    assert(row_size == sizeof(vv_bytes) && slice_size == sizeof(vv_slice));
    assert(view_align == _Alignof(vv_mutbytes) && ref_size == sizeof(const Packet *));
    assert(vive_narrow_cell(1, 0, &value) && value == 8);
    assert(!vive_narrow_cell(1, 1, &value));
    assert(vive_narrow_cell(2, 0, &value) && value == 1);
    assert(vive_edit_child(0, 3, &value) && value == 10);
    assert(vive_edit_child(0, 0, &value) && value == 0);
    assert(vive_edit_child(1, 3, &value) && value == 7);
    assert(vive_detached(0, &value) && value == 33);
    assert(vive_detached(1, &value) && value == 17);
    assert(vive_detached(2, &value) && value == 17);
    assert(vive_resident_slot(7, &value) && value == 7);
    assert(vive_chain(0, &value) && value == 42);
    assert(vive_chain(200000, &value) && value == 199999);
    assert(vive_loan_items(1, 1, 1, &value) && value == 110);
    assert(vive_loan_items(1, 1, 0, &value) && value == 10);
    assert(vive_loan_items(1, 3, 1, &value) && value == 3);
    assert(vive_loan_items(3, 0, 1, &value) && value == 103);
    assert(vive_repeat_sample(0, 0, &value) && value == 0);
    assert(vive_repeat_sample(7, 0, &value) && value == 0);
    assert(vive_repeat_sample(9, 0x80000000, &value) && value == 0x80000000);
    assert(!vive_repeat_sample(UINT64_MAX, 0, &value) && value == 0x80000000);
    assert(vive_last_sample(0, &value) && value == 0);
    assert(vive_last_sample(0x80000000, &value) && value == 0x80000000);
    assert(vive_resident_fields(0, 9, &value) && value == 3);
    assert(vive_resident_fields(0, 0, &value) && value == 2);
    assert(vive_resident_fields(1, 7, &value) && value == 0);
    assert(vive_exchange_image(0, &value) && value == 97);
    assert(vive_exchange_image(1, &value) && value == 7);
    assert(vive_mark_sheet(1, &value) && value == 10);
    assert(!vive_mark_sheet(2, &value) && value == 10);
    assert(vive_images(0, 1, &value) && value == 345);
    assert(vive_images(0, 0, &value) && value == 45);
    assert(vive_images(1, 1, &value) && value == 33);
    assert(vive_edit_buffer(&value) && value == 0);
    assert(vive_edit_entry(&value) && value == 31);
    assert(vive_selected_write(0, &value) && value == 2);
    assert(!vive_selected_write(1, &value) && value == 2);
    assert(vive_selected_operand(0, &value) && value == 18);
    assert(vive_selected_operand(1, &value) && value == 0);
    assert(!vive_selected_operand(2, &value) && value == 0);
    assert(vive_selected_shift(0, &value) && value == 2);
    assert(!vive_selected_shift(1, &value) && value == 2);
    assert(vive_selected(1, &value) && value == 28);
    assert(!vive_selected(2, &value) && value == 28);
    assert(vive_nested(1, &value) && value == 17);
    assert(vive_nested(2, &value) && value == 7);
    assert(vive_reuse_tag(3, &value) && value == 28);
    assert(vive_advance(8, &value) && value == 9);
    assert(vive_advance(7, &value) && value == 24);
    assert(vive_replace_twice(7, &value) && value == 21787);
    assert(vive_scale_rows(117, 3, &value) && value == 239);
    assert(vive_scale_rows(299, 3, &value) && value == 199);
    assert(!vive_scale_rows(UINT64_MAX, 3, &value) && value == 199);
    assert(!vive_scale_rows(1, UINT64_MAX, &value) && value == 199);
    assert(vive_fan(&value) && value == 9);
    assert(vive_update(41, 1, &value) && value == 42);
    assert(vive_update(UINT64_MAX, 1, &value) && value == UINT64_MAX);
    assert(vive_name_index(&value) && value == 1);
    assert(vive_ordered_fields(&value) && value == 1);
    assert(vive_assign_ids(1, &value) && value == 1);
    assert(vive_assign_ids(32, &value) && value == 3);
    vv_obj_Packet rows[2];
    assert(vive_make(-9, &rows[0]) && vive_make(5, &rows[1]));
    Packet packet;
    memcpy(&packet, &rows[0], sizeof packet);
    assert(packet.tag == 3 && packet.serial == 12345678);
    assert(packet.values[0] == -9 && packet.values[1] == 42 && packet.values[2] == -7);
    vv_obj_PacketPair pair;
    memcpy(pair.field_rows.data, rows, sizeof rows);
    int16_t sample = 17;
    assert(!vive_stamp_row(&pair, 2, 0, &sample) && sample == 17);
    assert(!memcmp(pair.field_rows.data, rows, sizeof rows));
    assert(!vive_stamp_row(&pair, 1, 3, &sample) && sample == 17);
    assert(pair.field_rows.data[1].field_serial == 91);
    assert(!memcmp(&pair.field_rows.data[0], &rows[0], sizeof rows[0]));
    assert(vive_stamp_row(&pair, 0, 0, &sample) && sample == -9);
    assert(pair.field_rows.data[0].field_serial == 91);
    int16_t result = -1;
    assert(vive_sample(rows, 1, &result) && result == 42);
    uint64_t words[] = {7, 11, 13};
    assert(!vive_fill_prefix(words, 3, 0) && !vive_fill_prefix(words, 3, 4));
    assert(words[0] == 7 && words[1] == 11 && words[2] == 13);
    assert(vive_fill_prefix(words, 3, 2) && words[0] == 11 && words[2] == 13);
    assert(vive_lookup(rows, 2, 1, 2, &result) && result == 7);
    assert(!vive_lookup(rows, 2, 1, 3, &result) && result == 7);
    assert(!vive_lookup(rows, 2, 2, 0, &result) && result == 7);
    assert(!vive_lookup(rows, SIZE_MAX, 0, 0, &result) && result == 7);
    assert(!vive_sample((const vv_obj_Packet *)((const char *)rows+1), 1, &result) && result == 7);
    rows[1].field_tag = 7;
    assert(!vive_lookup(rows, 2, 1, 0, &result) && result == 7);
    assert(!vive_make(32767, rows) && rows[0].field_serial == 12345678);
    /* Admission precedes any edit. After entry a refusal retains prior edits. */
    rows[1].field_serial = 81;
    assert(!vive_mark(&rows[1], rows, 0, &result) && rows[1].field_serial == 81);
    rows[1].field_tag = 2;
    assert(!vive_mark(rows, rows, 0, &result));
    assert(!vive_mark(rows, &rows[1], 0, &rows[0].field_values.data[1]));
    assert(rows[0].field_serial == 12345678);
    assert(!vive_mark(rows, &rows[1], 3, &result) && result == 7 && rows[0].field_serial == 81);
    assert(vive_mark(rows, &rows[1], 2, &result) && result == -7);
    uint64_t word;
    assert(vive_copied_array(7, &word) && word == 14);
    assert(vive_probe(3, &word) && word == 3);
    assert(through_owners(19, &word) && word == 19);
    assert(vive_roundtrip(-13, &result) && result == -13);
    assert(vive_reserve(-21, 80, &result) && result == -21);
    assert(vive_reserve(14, UINT64_MAX, &result) && result == 14);
}
