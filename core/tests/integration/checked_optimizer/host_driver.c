// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "vive_guarded.h"
#include "vive_dynamic.h"
#include "vive_stored.h"
#include "vive_observe_status.h"
#include <assert.h>

int main(void) {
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
}
