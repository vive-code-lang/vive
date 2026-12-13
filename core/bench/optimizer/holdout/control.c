#include "runtime.h"

bool holdout_allocations_denied;

void holdout_config(int deny) {
    holdout_allocations_denied = deny != 0;
    char *opts[] = {"holdout", "--allocation-fails"};
    vv_rt_config(1 + holdout_allocations_denied, opts);
}

/* Copy every ABI word once, with the count at the end so Rust can pop it and
   call Vec::dedup directly on the payload without shifting the whole vector. */
void holdout_copy_for_vec(uint64_t *dest, const uint64_t *words, size_t len) {
    memcpy(dest, words + 1, (len - 1) * sizeof *words);
    dest[len - 1] = words[0];
}
