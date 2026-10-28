#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include "unit.c"

#if OWNER
typedef vv_owner element;
#else
typedef uint64_t element;
#endif

struct fixture { vv_slice data; };

struct fixture *state_make(uint64_t n,uint64_t mode) {
    (void)mode;
    element *items=n ? calloc(n,sizeof *items) : NULL;
    assert(items || !n);
    for (size_t i=0;i<n;++i) {
        uint64_t id=i*UINT64_C(33)+7;
#if OWNER
        uint64_t *payload=malloc(2*sizeof *payload);
        assert(payload);
        payload[0]=id; payload[1]=id^90;
        items[i]=(vv_owner){payload,2};
#else
        items[i]=id;
#endif
    }
    struct fixture *f=malloc(sizeof *f);
    assert(f && vv_slice_open(&f->data,items,n,0,n,sizeof *items));
    return f;
}

bool state_query(const struct fixture *f,uint64_t mode,uint64_t *result) {
    vv_slice data=f->data;
    return TRAVERSE(&data,&mode,result);
}

void state_drop(struct fixture *f) {
#if OWNER
    const element *items=f->data.data;
    for (size_t i=0;i<f->data.len;++i) free(items[i].data);
#endif
    free((void *)f->data.data);
    free(f);
}
