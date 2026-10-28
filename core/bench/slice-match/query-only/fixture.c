#include <assert.h>
#include <stdint.h>
#include <stdlib.h>

#include "unit.c"

#if OWNER
typedef vv_owner cell;
#else
typedef uint64_t cell;
#endif

struct fixture { vv_slice data, pattern; };

static vv_slice cells(size_t count, size_t base, uint64_t mode, bool pattern) {
    cell *items = count ? calloc(count, sizeof *items) : NULL;
    assert(items || !count);
    for (size_t i = 0; i < count; ++i) {
        uint64_t v = (base+i)*UINT64_C(33)+7;
        if (i+1 == count && pattern && mode == 4) v ^= 1024;
        if (i+1 == count && !pattern && mode == 7) v = 0;
#if OWNER
        uint64_t *box = malloc(2*sizeof *box);
        assert(box);
        box[0] = v; box[1] = v^90;
        items[i] = (vv_owner){box,2};
#else
        items[i] = v;
#endif
    }
    vv_slice view;
    assert(vv_slice_open(&view,items,count,0,count,sizeof *items));
    return view;
}

struct fixture *state_make(uint64_t n, uint64_t mode) {
    uint64_t k = mode == 1 ? 1 : (mode >= 2 && mode <= 5 ? n/2 : 0);
    uint64_t base = mode == 1 ? n-1 : mode == 3 ? n-k : 0;
    struct fixture *s = malloc(sizeof *s);
    assert(s);
    s->data = cells(n,0,mode,false);
    s->pattern = cells(k,base,mode,true);
    return s;
}

bool state_query(const struct fixture *s, uint64_t mode, uint64_t *result) {
    vv_slice data = s->data, pat = s->pattern;
    return QUERY(&data,&pat,&mode,result);
}

static void drop_cells(vv_slice view) {
#if OWNER
    const cell *items = view.data;
    for (size_t i=0; i<view.len; ++i) free(items[i].data);
#endif
    free((void *)view.data);
}

void state_drop(struct fixture *s) {
    drop_cells(s->pattern);
    drop_cells(s->data);
    free(s);
}
