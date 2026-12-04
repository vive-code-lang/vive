#include "inline/lib.h"

template <auto Length>
static bool length(vv_slot_state *queue, uint64_t *value) {
    return Length(queue, 1, value);
}

bool length_elsewhere(vv_slot_state *queue, uint64_t *value) {
    return length<VIVE_INLINE_FN(vive_length_if)>(queue, value);
}
