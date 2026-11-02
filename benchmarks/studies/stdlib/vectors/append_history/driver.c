#include <assert.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef VIVE_APPEND
#define measure vive_append
#elif defined(CPP_APPEND)
#define measure cpp_append
#else
#define measure rust_append
#endif
extern bool measure(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,
                    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern uint64_t append_elapsed;
#ifdef CPP_CAPACITY
extern size_t cpp_initial_capacity,cpp_final_capacity;
#endif
int main(int argc,char **argv) {
    assert(argc==7);
    size_t n=strtoull(argv[1],NULL,10),prefix=strtoull(argv[2],NULL,10);
    size_t first=strtoull(argv[3],NULL,10),stop=strtoull(argv[4],NULL,10);
    size_t grow=strtoull(argv[5],NULL,10),repeats=strtoull(argv[6],NULL,10);
    size_t cap=grow?prefix:prefix+n, length=prefix+stop-first, expected_cap=cap;
    if (length>cap) {
        expected_cap=length>cap*2?length:cap*2;
        if (expected_cap<8) expected_cap=8;
    }
    size_t room=prefix+n+16;
    uint8_t *raw=malloc(n),*out=malloc(room),*gold=malloc(room);
    assert(raw && out && gold);
    for (size_t i=0;i<n;++i) raw[i]=(uint8_t)('A'+i%23);
    memset(gold,0xa5,room);
    memset(gold,'A',prefix);
    memcpy(gold+prefix,raw+first,stop-first);
    uint64_t expected=(uint64_t)length*33+expected_cap;
    for (size_t i=0;i<room;++i) expected=expected*257+gold[i];
    uint64_t total=0;
    for (size_t i=0;i<repeats;++i) {
        memset(out,0xa5,room);uint64_t sample=UINT64_MAX;
        assert(measure(raw,n,out,room,cap,prefix,first,stop,0,0,&sample));
        assert(sample==(uint64_t)length*33+expected_cap && !memcmp(out,gold,room));
        total+=expected;
    }
    printf("%" PRIu64 " %" PRIu64 "\n",total,append_elapsed);
#ifdef CPP_CAPACITY
    fprintf(stderr,"%zu %zu\n",cpp_initial_capacity,cpp_final_capacity);
#endif
    free(gold);free(out);free(raw);
}
