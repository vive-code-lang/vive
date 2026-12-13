/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_remember.h"
#include "vive_increment.h"
#include "runtime.h"
#include <assert.h>
#include <stdlib.h>

static bool refuse;
void *snapshot_malloc(size_t n) { return refuse ? NULL : malloc(n); }

int main(void) {
    vv_slot_state a = {0}, b = {0};
    uint64_t value = 0;
    assert(vive_remember(&a, 0, 17, &value) && value == 17);
    assert(vive_remember(&b, 0, 23, &value) && value == 23);
    assert(!vive_remember(&a, 0, 9, &value) && value == 23);
    assert(vive_remember(&a, 1, 0, &value) && value == 17);
    assert(!vive_remember(&a, 2, 0, &value));
    assert(!vive_remember(&a, 0, 7, &value));
    vv_slot_state_dispose(&a);
    assert(vive_remember(&b, 1, 0, &value) && value == 23);
    vv_slot_state_dispose(&b);

    uint64_t words[] = {41, 9};
    uint64_t local[1];
    vv_word_workspace scratch = {.data = local, .capacity = 1};
    assert(vive_increment(&scratch, words, 1, &value) && value == 42 && words[0] == 41);
    vv_rt_allocation_policy.fail_all = true;
    assert(!vive_increment(&scratch, words, 1, &value) && value == 42);
    vv_rt_allocation_policy.fail_all = false;
    refuse = true;
    assert(!vive_increment(&scratch, words, 2, &value) && value == 42);
    words[0] = 5;
    assert(vive_increment(&scratch, words, 1, &value) && value == 6 && words[0] == 5);
    assert(!vive_increment(&scratch, NULL, 0, &value) && value == 6);
    refuse = false;
    assert(vive_increment(&scratch, words, 2, &value) && value == 6);
    vv_word_workspace_dispose(&scratch);
}

