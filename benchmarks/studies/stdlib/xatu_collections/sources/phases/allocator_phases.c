#define _GNU_SOURCE
#include <inttypes.h>
#include <malloc.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <unistd.h>
struct snapshot {int64_t arena,used,available,top,brk,minor,major;};
static struct snapshot edges[6];
static unsigned marks;
static bool armed,tracing;
extern bool vive_map_phases(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
bool map_phase_mark(uint64_t e){
    if(!armed)return true;
    if(e<1||e>6||e!=++marks)abort();
    if(tracing){char msg[]="EDGE 0\n";msg[5]='0'+e;if(write(2,msg,sizeof msg-1)!=sizeof msg-1)abort();}
    struct mallinfo2 m=mallinfo2();struct rusage u;if(getrusage(RUSAGE_THREAD,&u))abort();
    edges[e-1]=(struct snapshot){m.arena,m.uordblks,m.fordblks,m.keepcost,(uintptr_t)sbrk(0),u.ru_minflt,u.ru_majflt};
    return true;
}
static uint64_t expected(uint64_t n,uint64_t batch,uint64_t salt){
    uint64_t h=7;for(uint64_t j=0;j<batch;++j)for(uint64_t i=0;i<n;++i)h=h*33+((salt+(j&255)+i)^90);return h;
}
int main(int argc,char **v){
    if(argc!=7)return 1;
    uint64_t n=strtoull(v[1],0,10),b=strtoull(v[2],0,10),reserve=strtoull(v[3],0,10),out;
    unsigned repeats=strtoul(v[4],0,10);
    if(strtoul(v[5],0,10)&&!mallopt(M_TRIM_THRESHOLD,-1))return 2;
    tracing=strtoul(v[6],0,10);static char buffer[65536];setvbuf(stdout,buffer,_IOFBF,sizeof buffer);
    if(!vive_map_phases(n,b,5,reserve,&out)||out!=expected(n,b,5))return 3;
    armed=true;
    for(unsigned k=0;k<repeats;++k){
        marks=0;uint64_t salt=5+(k&255);
        if(!vive_map_phases(n,b,salt,reserve,&out)||out!=expected(n,b,salt)||marks!=6)return 4;
        for(unsigned ph=0;ph<3;++ph){
            struct snapshot a=edges[2*ph],z=edges[2*ph+1];
            printf("%u\t%u\t%" PRId64 "\t%" PRId64 "\t%" PRId64 "\t%" PRId64 "\t%" PRId64 "\t%" PRId64 "\t%" PRId64 "\t%" PRIu64 "\n",k,ph+1,z.arena-a.arena,z.used-a.used,z.available-a.available,z.top-a.top,z.brk-a.brk,z.minor-a.minor,z.major-a.major,out);
        }
    }
}
