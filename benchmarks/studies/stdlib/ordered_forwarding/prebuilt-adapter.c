#include "UNIT_C"
#include <assert.h>
#include <stdlib.h>

void *phase_prepare(const uint8_t *keys,size_t n) {
    TREE_TYPE *tree=malloc(sizeof *tree);
    assert(tree && BUILD_WORD_TREE((vv_bytes){keys,n},tree));
    return tree;
}
bool phase_run(const void *state,const uint8_t *plan,size_t n,uint64_t fork,
               uint8_t *out,size_t cap,uint64_t *written) {
    const TREE_TYPE *root=state;
    return REPLAY_PROJECTION(&root,(vv_bytes){plan,n},fork,(vv_mutbytes){out,cap},written);
}
void phase_drop(void *state) {
    DROP_WORD_TREE(state);
    free(state);
}
