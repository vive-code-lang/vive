#define _GNU_SOURCE
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>
#include <valgrind/callgrind.h>

extern bool benchmark_text(const uint8_t *, size_t, uint8_t *, size_t, size_t *);
struct block { uint8_t *data; uint32_t size; uint8_t text[140]; };
static uint64_t clock_ns(clockid_t id) {
    struct timespec ts;
    clock_gettime(id,&ts);
    return (uint64_t)ts.tv_sec*1000000000 + ts.tv_nsec;
}
static bool scan(const struct block *blocks, unsigned count) {
    for (unsigned i=0; i<count; ++i) {
        uint8_t out[139]; size_t written = 0;
        if (!benchmark_text(blocks[i].data,blocks[i].size,out,sizeof out,&written) || written!=blocks[i].text[0] || memcmp(out,blocks[i].text+1,written)) return false;
    }
    return true;
}
int main(int argc, char **argv) {
    if (argc!=4) return 2;
    FILE *f=fopen(argv[1],"rb");
    uint32_t count;
    if (!f || fread(&count,sizeof count,1,f)!=1) return 3;
    struct block *blocks=calloc(count,sizeof *blocks);
    if (!blocks) return 4;
    uint64_t total=0;
    for (unsigned i=0; i<count; ++i) {
        struct block *b=blocks+i;
        if (fread(&b->size,sizeof b->size,1,f)!=1 || fread(b->text,1,sizeof b->text,f)!=sizeof b->text) return 3;
        b->data=malloc(b->size);
        if (!b->data || fread(b->data,1,b->size,f)!=b->size) return 4;
        total+=b->size;
    }
    if (fgetc(f)!=EOF || fclose(f)) return 3;
    unsigned runs=strtoul(argv[2],NULL,10), warm=strtoul(argv[3],NULL,10);
    for (unsigned i=0;i<warm;++i) if (!scan(blocks,count)) return 5;
    struct rusage before,after;
    if (getrusage(RUSAGE_SELF,&before)) return 6;
    uint64_t wall=clock_ns(CLOCK_MONOTONIC_RAW),cpu=clock_ns(CLOCK_PROCESS_CPUTIME_ID);
    CALLGRIND_START_INSTRUMENTATION;
    for(unsigned i=0;i<runs;++i) if (!scan(blocks,count)) return 5;
    CALLGRIND_STOP_INSTRUMENTATION;
    cpu=clock_ns(CLOCK_PROCESS_CPUTIME_ID)-cpu;wall=clock_ns(CLOCK_MONOTONIC_RAW)-wall;
    if (getrusage(RUSAGE_SELF,&after)) return 6;
    printf("{\"rows\":%u,\"bytes\":%llu,\"iterations\":%u,\"warmups\":%u,\"result\":\"%u\","
           "\"voluntary\":%ld,\"involuntary\":%ld,\"cpu_ns\":%llu,\"wall_ns\":%llu}\n",
           count,(unsigned long long)total,runs,warm,runs,after.ru_nvcsw-before.ru_nvcsw,
           after.ru_nivcsw-before.ru_nivcsw,(unsigned long long)cpu,(unsigned long long)wall);
    for (unsigned i=0;i<count;++i) free(blocks[i].data);
    free(blocks);
    return 0;
}
