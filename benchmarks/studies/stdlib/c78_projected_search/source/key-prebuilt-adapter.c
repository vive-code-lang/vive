#include "unit.c"
#include <assert.h>
#include <stdlib.h>

void *prepare_query(size_t n) {
    vv_slice *s=malloc(sizeof *s);
    vv_owner *cells=n?calloc(n,sizeof *cells):NULL;
    assert(s&&(!n||cells));
    for(size_t i=0;i<n;++i) {
        uint64_t values[2]={4*(i/4),i};
        assert(vv_owner_from(&cells[i],values,2));
    }
    *s=(vv_slice){cells,n};return s;
}
uint64_t run_query(const void *state,uint64_t needle) {
    uint64_t result;
    assert(QUERY(state,&needle,&result));
    return result;
}
void drop_query(void *state) {
    vv_slice *s=state;vv_owner *cells=(vv_owner*)s->data;
    for(size_t i=0;i<s->len;++i) vv_owner_drop(&cells[i]);
    free(cells);free(s);
}
