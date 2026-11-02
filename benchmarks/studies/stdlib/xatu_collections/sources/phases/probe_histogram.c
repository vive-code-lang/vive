#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static bool armed;
static uint64_t cap, step, queries, probes, maxstep, hist[1025];
bool map_phase_mark(uint64_t e) { if(e==3) armed=true; if(e==4) armed=false; return true; }
void probe_begin(uint64_t c) { if(armed){if(cap && cap!=c)abort();cap=c;step=0;} }
void probe_touch(void) { if(armed) ++step; }
void probe_end(void) { if(armed){if(!step||step>=1025)abort();++queries;probes+=step;++hist[step];if(step>maxstep)maxstep=step;} }
extern bool vive_map_phases(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
static uint64_t key(uint64_t x) {
#if PROFILE==1
    return x<<8;
#elif PROFILE==2
    x^=x>>30; x*=UINT64_C(13787848793156543929); x^=x>>27; x*=UINT64_C(10723151780598845931); return x^(x>>31);
#else
    return x;
#endif
}
int main(int argc,char **v) {
    if(argc!=5)return 1;
    uint64_t n=strtoull(v[1],0,10),b=strtoull(v[2],0,10),salt=strtoull(v[3],0,10),reserve=strtoull(v[4],0,10),out,h=7;
    for(uint64_t j=0;j<b;++j)for(uint64_t i=0;i<n;++i)h=h*33+(key(salt+(j&255)+i)^90);
    if(!vive_map_phases(n,b,salt,reserve,&out)||out!=h||queries!=n*b)return 2;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64,cap,queries,probes,maxstep,out);
    for(uint64_t i=1;i<=maxstep;++i)printf(" %" PRIu64,hist[i]);puts("");return 0;
}
