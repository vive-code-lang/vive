#include "inline/lib.h"

template <auto Length>
static bool length(vv_slot_state *queue, uint64_t *value) {
    return vive::entry<Length>(queue, 1, value);
}

bool length_elsewhere(vv_slot_state *queue, uint64_t *value) {
    static_assert(vive::entry<vive_length_if> == &VIVE_INLINE_FN(vive_length_if));
    // The local note worker lives in a separate header.
    static_assert(vive::entry<vive_take_note> == &vive_take_note);
    return length<vive_length_if>(queue, value);
}
