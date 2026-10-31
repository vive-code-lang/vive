/* Generic guarded observer: no expected header or mutation results embedded. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#if INPUT_WORDS == 2
#define ARGS const uint8_t *,size_t,uint64_t,uint64_t
#define VALUES data,count,first,last
#else
#define ARGS const uint8_t *,size_t
#define VALUES data,count
#endif
#if OUTPUT_WORDS == 4
extern bool vive_mutant(ARGS,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
#define RESULTS &out[0],&out[1],&out[2],&out[3]
#else
extern bool vive_mutant(ARGS,uint64_t *,uint64_t *);
#define RESULTS &out[0],&out[1]
#endif

int main(int argc,char **argv) {
    if (argc!=5) return 2;
    size_t count=strlen(argv[1])/2,page=(size_t)sysconf(_SC_PAGESIZE);
    if (strlen(argv[1])%2 || count>page) return 2;
    uint8_t *region=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (region==MAP_FAILED || mprotect(region+page,page,PROT_READ|PROT_WRITE)) return 3;
    uint8_t *data=region+(strcmp(argv[4],"left") ? 2*page-count:page);
    for (size_t i=0;i<count;i++) {
        char pair[3]={argv[1][2*i],argv[1][2*i+1],0},*end;
        unsigned long value=strtoul(pair,&end,16);
        if (*end || value>255) return 2;
        data[i]=(uint8_t)value;
    }
    if (mprotect(region+page,page,PROT_READ)) return 3;
    char *end1,*end2;
    uint64_t first=strtoull(argv[2],&end1,10),last=strtoull(argv[3],&end2,10);
    if (*end1 || *end2 || !*argv[2] || !*argv[3]) return 2;
    uint64_t out[OUTPUT_WORDS];
    for (unsigned i=0;i<OUTPUT_WORDS;i++) out[i]=UINT64_MAX-i;
    bool ok=vive_mutant(VALUES,RESULTS);
    if (!ok) for (unsigned i=0;i<OUTPUT_WORDS;i++) if (out[i]!=UINT64_MAX-i) return 4;
    printf("{\"ok\":%s,\"words\":[",ok ? "true":"false");
    if (ok) for (unsigned i=0;i<OUTPUT_WORDS;i++) printf("%s%" PRIu64,i ? ",":"",out[i]);
    puts("]}");
    if (munmap(region,3*page)) return 3;
    return 0;
}
