/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

static bool refuse;
static void *attempt(void *old, size_t bytes) { return refuse ? NULL : realloc(old, bytes); }
#define VV_REALLOC attempt
#define VV_COMPACT_SLOT_METADATA 1
#include "vive_core.h"

static bool expected[257];
static unsigned value[257];

static void compare(const vv_slots *s) {
    size_t live = 0;
    for (size_t i=0; i<s->cap; ++i) {
        assert(vv_slots_has_runs(s,i) == expected[i] && vv_slots_vacant_runs(s,i) != expected[i]);
        if (expected[i]) { ++live; assert(((unsigned *)s->data)[i] == value[i]); }
        size_t first=i;
        uint64_t mask=0;
        while (first<s->cap && !expected[first]) ++first;
        for (size_t j=i; j<s->cap && j-i<64; ++j)
            if (expected[j]) mask |= UINT64_C(1) << (j-i);
        assert(vv_slots_find_runs(s,i,s->cap) == first && vv_slots_mask_runs(s,i) == mask);
    }
    assert(s->len == live);
}

static void put(vv_slots *s, size_t i, unsigned record) {
    assert(vv_slots_vacant_runs(s,i));
    ((unsigned *)s->data)[i] = value[i] = record;
    assert(vv_slots_change_one(s,i,true));
    assert(!vv_slots_change_one(s,i,true));
    expected[i]=true;
}
static unsigned take(vv_slots *s, size_t i) {
    assert(vv_slots_has_runs(s,i));
    unsigned x=((unsigned *)s->data)[i];
    assert(vv_slots_change_one(s,i,false));
    assert(!vv_slots_change_one(s,i,false));
    expected[i]=false;
    return x;
}

int main(void) {
    vv_slots s;
    assert(vv_slots_init_runs(&s,7,sizeof(unsigned)));
    for (size_t i=0;i<6;++i) put(&s,i,(unsigned)i);
    assert(vv_slots_reserve_runs(&s,128,sizeof(unsigned)));
    for (size_t i=6;i<35;++i) put(&s,i,(unsigned)i);
    for (size_t i=113;i<128;++i) put(&s,i,(unsigned)i);
    unsigned ticket=take(&s,15);
    assert(vv_run_count(s.used,s.cap)==4);
    compare(&s);
    put(&s,15,ticket);
    refuse=true;
    assert(!vv_slots_reserve_runs(&s,257,sizeof(unsigned)));
    compare(&s);
    refuse=false;
    assert(vv_slots_reserve_runs(&s,257,sizeof(unsigned)));
    assert(vv_slots_move_within_runs(&s,113,128,118,sizeof(unsigned)));
    memmove(value+118,value+113,15*sizeof(unsigned));
    memset(expected+113,0,5);
    memset(expected+128,1,5);
    assert(!vv_slots_move_within_runs(&s,0,15,123,sizeof(unsigned)));
    assert(!vv_slots_rotate_runs(&s,30,32,40,sizeof(unsigned)));
    assert(vv_slots_rotate_runs(&s,0,7,35,sizeof(unsigned)));
    for (unsigned i=0;i<35;++i) value[i]=(i+7)%35;
    compare(&s);
    (void)take(&s,5);
    (void)take(&s,9);
    assert(!vv_run_count(s.used,s.cap));
    compare(&s);
    unsigned state=71;
    for (unsigned n=0;n<300;++n) {
        state=state*1664525u+1013904223u;
        size_t i=state%s.cap;
        if (expected[i]) (void)take(&s,i); else put(&s,i,state);
        compare(&s);
    }
    vv_slots_free(&s);
    return 0;
}
