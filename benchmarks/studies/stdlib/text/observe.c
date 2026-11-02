// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Two separate observers keep allocator interposition out of guest instruction counts.
#ifdef VIVE_TEXT_INSTRUCTIONS
#include <valgrind/callgrind.h>
void vive_text_observe(unsigned phase) {
    if (phase == 1) CALLGRIND_START_INSTRUMENTATION;
    else CALLGRIND_STOP_INSTRUMENTATION;
}
#else
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern void *__libc_malloc(size_t), *__libc_calloc(size_t, size_t), *__libc_realloc(void *, size_t);
extern void __libc_free(void *);
static bool active;
static uint64_t allocations, resizes, releases, requested;

void *malloc(size_t bytes) {
    if (active) { ++allocations; requested += bytes; }
    return __libc_malloc(bytes);
}
void *calloc(size_t n, size_t width) {
    if (active) { ++allocations; requested += n * width; }
    return __libc_calloc(n,width);
}
void *realloc(void *ptr, size_t bytes) {
    if (active) { ++resizes; requested += bytes; }
    return __libc_realloc(ptr,bytes);
}
void free(void *ptr) {
    if (active && ptr) ++releases;
    __libc_free(ptr);
}
void vive_text_observe(unsigned phase) {
    if (phase == 1) {
        allocations = resizes = releases = requested = 0;
        active = true;
    } else {
        active = false;
        fprintf(stderr,"VIVE_TEXT_ALLOCATION %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                allocations,resizes,releases,requested);
    }
}
#endif
