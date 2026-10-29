#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>

bool vive_observe(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                  uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_progress(uint64_t, uint64_t *);

int main(int argc, char **argv) {
    if (argc==2) {
        uint64_t result;
        puts("entered"); fflush(stdout);
        assert(vive_progress(strcmp(argv[1],"stall")==0 ? 0 : UINT64_MAX, &result));
        assert(result==23);
        return 0;
    }
    size_t cases=0, len;
    while (scanf("%zu",&len)==1) {
        uint8_t bytes[33];
        uint64_t input[5],ok,want[4],out[4];
        for (size_t i=0;i<len;++i) bytes[i]=(uint8_t)(17*i+29);
        for (size_t i=0;i<5;++i) assert(scanf("%" SCNu64,&input[i])==1);
        assert(scanf("%" SCNu64,&ok)==1);
        for (size_t i=0;i<4;++i) { assert(scanf("%" SCNu64,&want[i])==1); out[i]=0xdeadd00d; }
        assert(vive_observe(bytes,len,input[0],input[1],input[2],input[3],input[4],
                            &out[0],&out[1],&out[2],&out[3])==ok);
        assert(!memcmp(out,want,sizeof out));
        for (size_t i=0;i<len;++i) { unsigned byte; assert(scanf("%u",&byte)==1 && bytes[i]==byte); }
        ++cases;
    }
    assert(cases);
    printf("%zu complete Core frames matched\n",cases);
}
