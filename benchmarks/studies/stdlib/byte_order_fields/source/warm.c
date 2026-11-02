#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>

extern bool vive_cmp(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
static const size_t lengths[] = {0,7,8,16,32,36,40,64,128,256,1138,1470,8192};
int main(void) {
    uint8_t left[8200], right[8200];
    uint64_t result[32];
    const bool reverse = getenv("SCAN_REVERSE")[0] == '1';
    const size_t count = sizeof(lengths)/sizeof(*lengths);
    for (size_t z=0; z<count; ++z) {
        size_t n=lengths[reverse ? count-1-z : z];
        for (unsigned mindex=0; mindex<5; ++mindex) {
            unsigned mode=reverse?4-mindex:mindex;
            if (mode && !n) continue;
            for (size_t i=0;i<n+7;++i) left[i]=right[i]=(uint8_t)((i*17+3)%251);
            size_t differing=mode==1?0:mode==2?n/2:n-1;
            if (mode && mode!=4) right[3+differing]=left[3+differing]+1;
            size_t m=mode==4?n-1:n;
            uint64_t expected=!mode?1:mode==4?2:0;
            char name[70];snprintf(name,sizeof(name),"%zu-%u",n,mode);
            if (!vive_cmp(left+3,n,right+3,m,&result[0]) || result[0]!=expected) return 4;
            CALLGRIND_ZERO_STATS;
            CALLGRIND_START_INSTRUMENTATION;
            for (unsigned rep=0;rep<32;++rep)
                if (!vive_cmp(left+3,n,right+3,m,&result[rep])) return 2;
            CALLGRIND_DUMP_STATS_AT(name);
            CALLGRIND_STOP_INSTRUMENTATION;
            for (unsigned rep=0;rep<32;++rep) if (result[rep]!=expected) return 3;
        }
    }
    puts("61 checked cells");
}
