#include "lines.h"
#include <assert.h>

static vv_obj_Cell sum, cells[2];

bool visit_cells(bool (*add)(void *, vv_obj_Cell *, vv_obj_Cell *, size_t, vv_obj_Cell, uint64_t *),
                 void *ctx, uint64_t *out) {
    vv_obj_Cell delta = {.field_value = 3};
    return add(ctx, &sum, cells, 2, delta, out);
}

int main(void) {
    uint64_t result = 89;
    assert(!vive_accumulate(0, &result) && result == 89);
    assert(sum.field_value == 3 && cells[0].field_value == 3);
    assert((vive_accumulate)(1, &result) && result == 6);
    assert(sum.field_value == 6 && cells[1].field_value == 6);
    assert(!vive_accumulate(2, &result) && result == 6);
    assert(sum.field_value == 9 && cells[1].field_value == 6);
}
