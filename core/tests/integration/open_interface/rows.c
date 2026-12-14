#include "vive_summary.providers.h"
#include "vive_summary.h"

static bool labels(const void *state, uint64_t id, const vv_bytes **out, size_t *len) {
    if (id > 3) return false;
    *out = state;
    *len = id;
    return true;
}

static bool count(const void *state, const vv_bytes *rows, size_t len, uint64_t *n) {
    (void)state;
    *n = 0;
    for (size_t i = 0; i < len; ++i)
        if (rows[i].len && rows[i].data[0] == 'X') ++*n;
    return true;
}

bool label_octets(const vv_bytes *rows, size_t len, uint64_t *n) {
    *n = 0;
    for (size_t i = 0; i < len; ++i) *n += rows[i].len;
    return true;
}

int main(void) {
    const uint8_t text[] = {'X', 'Y'};
    const vv_bytes rows[] = {{text, 2}, {NULL, 0}, {text + 1, 1}};
    const vv_table_vv_obj_Catalog methods = {labels, count};
    const vv_obj_Catalog view = {rows, &methods};
    struct vive_summary_result r = vive_summary(&view, 3);
    assert(r.ok && r.out_used == 1 && r.out_size == 3);
    r = vive_summary(&view, 0);
    assert(r.ok && r.out_used == 0 && r.out_size == 0);
    assert(!vive_summary(&view, 4).ok);
}
