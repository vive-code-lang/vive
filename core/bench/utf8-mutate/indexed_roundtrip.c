#include "../owned-vector/owner_trace.h"
#include "unit.c"

static const uint8_t original[] = {'A',0xc2,0xa2,'B','C','D','E','F'};
static void run_one(FILE *oracle, uint64_t code, unsigned *accepted) {
    uint8_t scalar[5], frame[26], expected[26];
    assert(fread(scalar,1,5,oracle)==5);
    memset(frame,0xa5,sizeof(frame)); memset(expected,0xa5,sizeof(expected));
    trace_begin(-1);
    uint64_t result=UINT64_MAX;
    bool ok=vive_roundtrip(original,sizeof(original),frame+1,24,code,&result);
    assert(ok==(scalar[0]!=0));
    if (ok) {
        ++*accepted;
        expected[1]=original[0];
        memcpy(expected+2,scalar+1,scalar[0]);
        memcpy(expected+2+scalar[0],original+1,sizeof(original)-1);
        memcpy(expected+17,original,sizeof(original));
        assert(result==code && attempts==2);
    } else {
        assert(result==UINT64_MAX && attempts==0);
    }
    assert(!count && !n_events && !memcmp(frame,expected,sizeof(frame)));
}
int main(int argc,char **argv) {
    assert(argc==2);
    FILE *oracle=fopen(argv[1],"rb");assert(oracle);
    unsigned accepted=0;
    for(uint64_t code=0;code<=0x110000;++code)run_one(oracle,code,&accepted);
    run_one(oracle,UINT32_MAX,&accepted);run_one(oracle,UINT64_MAX,&accepted);
    assert(fgetc(oracle)==EOF && accepted==1112064);fclose(oracle);
    printf("1114115 attempts, %u complete indexed scalar round trips\n",accepted);
}
