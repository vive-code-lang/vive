#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static uint64_t depth, allocations, releases;
static void *count_realloc(void *old, size_t bytes) {
    assert(!old && bytes);
    void *p=realloc(old,bytes);
    if (p && ++allocations==depth) {
        fprintf(stderr,"last-allocation=%"PRIu64"\n",allocations); fflush(stderr);
    }
    return p;
}
static void count_free(void *p) {
    if (p) ++releases;
    free(p);
}
#define VV_REALLOC count_realloc
#define VV_FREE count_free
#include PROGRAM
static void *worker(void *unused) {
    (void)unused;
    pthread_attr_t actual;
    assert(pthread_getattr_np(pthread_self(),&actual)==0);
    void *bottom; size_t bytes; assert(pthread_attr_getstack(&actual,&bottom,&bytes)==0);
    assert(pthread_attr_destroy(&actual)==0);
    fprintf(stderr,"stack=%zu\n",bytes);
    uint64_t out=~0ULL;
    bool ok=vive_chain_drop(depth,&out);
    assert(ok && out==depth && allocations==depth && releases==depth);
    printf("returned=%"PRIu64" allocated=%"PRIu64" released=%"PRIu64"\n",out,allocations,releases);
    return NULL;
}
int main(int argc, char **argv) {
    assert(argc==3);
    depth=strtoull(argv[1],NULL,10);
    pthread_attr_t a; assert(pthread_attr_init(&a)==0);
    size_t bytes=strtoull(argv[2],NULL,10);
    if (bytes) assert(pthread_attr_setstacksize(&a,bytes)==0);
    pthread_t t; assert(pthread_create(&t,&a,worker,NULL)==0);
    assert(pthread_attr_destroy(&a)==0);
    assert(pthread_join(t,NULL)==0);
}
