#include "../owned-vector/owner_trace.h"

#ifdef SCALAR_CORPUS
#include "scalar-unit.c"

static void scalar(FILE *oracle,uint64_t word,uint64_t *valid) {
    uint8_t expect[5],out[6];
    assert(fread(expect,1,5,oracle)==5);
    memset(out,0xa5,sizeof(out));uint64_t width=UINT64_MAX;
    trace_begin(-1);
    assert(vive_scalar(out+1,4,word,&width));
    assert(width==expect[0] && !memcmp(out+1,expect+1,4));
    assert(out[0]==0xa5 && out[5]==0xa5 && count==0 && n_events==0);
    assert(attempts==(width!=0));*valid+=width!=0;
}
int main(int argc,char **argv) {
    assert(argc==2);FILE *oracle=fopen(argv[1],"rb");assert(oracle);
    uint64_t valid=0;
    for (uint64_t word=0; word<=0x110000; ++word) scalar(oracle,word,&valid);
    scalar(oracle,UINT32_MAX,&valid);scalar(oracle,UINT64_MAX,&valid);
    assert(fgetc(oracle)==EOF);fclose(oracle);
    printf("1114115 code points and oversized words, %" PRIu64 " scalars\n",valid);
}
#else
#include "history-unit.c"

#ifdef OBSERVE_APPEND
static struct block before;
static unsigned before_count, before_attempts, phases;
static uint64_t held_refusals, same_backing, grown_backing;
bool mutation_checkpoint(uint64_t phase,uint64_t tag) {
    assert(phase==++phases && count<=1 && n_events==0);
    if (phase==1) {
        before_attempts=attempts;
        before_count=count;
        if (count) before=live[0];
    } else {
        assert(phase==2);
        bool same=count==before_count &&
            (!count || (live[0].ptr==before.ptr && live[0].bytes==before.bytes && live[0].attempt==before.attempt));
        /* These mutations retain storage on refusal and when growth is unnecessary. */
        if (tag || attempts == before_attempts) assert(same);
        if (tag) ++held_refusals;
        if (same) ++same_backing; else ++grown_backing;
    }
    return true;
}
#endif

int main(void) {
    uint64_t cap,fill,action,arg,lo,hi,deny_at;char hex[1025];
    while(scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %1024s",
                &cap,&fill,&action,&arg,&lo,&hi,&deny_at,hex)==8) {
        size_t n=hex[0]=='-' ? 0 : strlen(hex)/2;
        uint8_t raw[512],frame[1026];
        for (size_t i=0;i<n;++i) {unsigned b;assert(sscanf(hex+2*i,"%2x",&b)==1);raw[i]=(uint8_t)b;}
        memset(frame,0xa5,sizeof(frame));uint64_t result=UINT64_MAX;
        trace_begin(deny_at==UINT64_MAX ? -1 : (int)deny_at);
#ifdef OBSERVE_APPEND
        phases=0;
#endif
        bool ok=vive_mutate(raw,n,frame+1,1024,cap,fill,action,arg,lo,hi,&result);
        assert(count==0 && n_events==0 && frame[0]==0xa5);
#ifdef OBSERVE_APPEND
        assert(phases==(ok ? 2 : 0));
#endif
        size_t used=0;
        if (ok) {
            uint64_t tag,len;memcpy(&tag,frame+1,8);memcpy(&len,frame+9,8);
            assert(tag==result && len<=992);used=32+(size_t)len;
        } else assert(result==UINT64_MAX);
        for (size_t k=used+1;k<sizeof(frame);++k) assert(frame[k]==0xa5);
        printf("%u %u",ok,attempts);
        if (ok) {
            putchar(' ');
            for (size_t k=0;k<used;++k) printf("%02x",frame[k+1]);
        }
        putchar('\n');
    }
#ifdef OBSERVE_APPEND
    fprintf(stderr,"%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",held_refusals,same_backing,grown_backing);
#endif
}
#endif
