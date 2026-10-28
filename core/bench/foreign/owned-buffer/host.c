#include <dirent.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void expect(int ok) { if (!ok) abort(); }

static uintptr_t allocation;
static unsigned attempts, frees;
static uint64_t last_word;
static int deny_alloc;
static void *observe_resize(void *p, size_t n) {
    expect(!p && !allocation && n == sizeof(uint64_t));
    ++attempts;
    if (deny_alloc) return NULL;
    p=malloc(n);
    allocation=(uintptr_t)p;
    return p;
}
static void observe_free(void *p) {
    if (!p) return;
    expect((uintptr_t)p==allocation && !frees);
    memcpy(&last_word,p,sizeof(last_word));
    ++frees;
    free(p);
}
#define VV_REALLOC observe_resize
#define VV_FREE observe_free
#include "provider.c"
#include "checked.c"

static size_t fd_count(void) {
    DIR *d=opendir("/proc/self/fd");
    expect(d != NULL);
    size_t n=0;
    while (readdir(d)) ++n;
    expect(closedir(d)==0);
    return n;
}
int main(void) {
    uint64_t mode, gen, payload, initial;
    const size_t baseline_fds=fd_count();
    unsigned width, io_fail, pending, stale;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %u %u %u %u %d",
                 &mode,&gen,&payload,&initial,&width,&io_fail,&pending,&stale,&deny_alloc)==9) {
        expect(!open_fds && !registry[0].id && !registry[1].id && width<=sizeof(uint64_t));
        issued=joins=releases=pending_polls=stale_notices=0;
        ack_while_owned=ack_after_return=0;
        attempts=frees=0; allocation=original_address=kernel_address=return_address=0;
        last_word=0;
        next_plan=(struct read_plan){.kind=io_fail ? io_failure:bytes_feed,
            .bytes=width,.payload=payload,.deny_publish=mode==0,.first_pending=(int)pending,
            .stale_wire=(int)stale};
        uint64_t v[6]={29,29,29,29,29,29};
        int ok=vive_owned_provider(mode,gen,initial,v,v+1,v+2,v+3,v+4,v+5);
        expect(!open_fds && !registry[0].id && !registry[1].id);
        expect(fd_count()==baseline_fds);
        if (issued) expect(allocation && allocation==original_address &&
                           allocation==kernel_address && allocation==return_address);
        printf("%" PRIu64 " %" PRIu64 " %u %u %u %u %d %d",mode,gen,width,io_fail,pending,stale,deny_alloc,ok);
        for (size_t i=0;i<6;++i) printf(" %" PRIu64,v[i]);
        printf(" %u %u %u %u %u %u %u %u %u %u %" PRIu64
               " %" PRIuPTR " %" PRIuPTR " %" PRIuPTR " %" PRIuPTR "\n",attempts,frees,issued,joins,releases,
               ack_while_owned,ack_after_return,pending_polls,stale_notices,open_fds,last_word,
               allocation,original_address,kernel_address,return_address);
    }
    return ferror(stdin)!=0;
}
