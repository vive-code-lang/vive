#include "owner_trace.h"
static void *original_ptr;
static unsigned original_releases;
static void *observed_resize(void *old,size_t size) {
    if (old) assert(old!=original_ptr);
    void *p=move(old,size);
    if(attempts==1) original_ptr=p;
    return p;
}
static void observed_drop(void *ptr) {
    if(ptr && ptr==original_ptr) ++original_releases;
    release(ptr);
}
#undef VV_REALLOC
#undef VV_FREE
#define VV_REALLOC observed_resize
#define VV_FREE observed_drop
#include "unit.c"
void case_trace_begin(int denied) {
    assert(count==0); original_ptr=NULL; original_releases=0; trace_begin(denied);
}
unsigned case_trace_end(void) {
    assert(count==0 && original_releases==(original_ptr!=NULL));
    return attempts;
}
