#define _GNU_SOURCE
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#include <sys/resource.h>
#include <time.h>
#include <sys/mman.h>
#include <unistd.h>
#include <valgrind/callgrind.h>

bool vive_valid_utf8(const uint8_t *, size_t);
struct input { uint8_t *bytes; size_t size; bool valid; };
static uint64_t ns(clockid_t which) {
    struct timespec t;
    if (clock_gettime(which,&t)) exit(6);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
static unsigned validate(const struct input *inputs,unsigned count) {
    unsigned valid=0;
    for (unsigned i=0;i<count;++i) valid+=vive_valid_utf8(inputs[i].bytes,inputs[i].size);
    return valid;
}
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    FILE *file = fopen(argv[1], "rb");
    if (!file) return 2;
    uint32_t count;
    if (fread(&count, sizeof count, 1, file) != 1) return 3;
    struct input *inputs = calloc(count, sizeof *inputs);
    size_t page = sysconf(_SC_PAGESIZE);
    for (size_t i=0; i<count; ++i) {
        uint32_t size;
        if (fread(&size,4,1,file)!=1) return 3;
        int valid = fgetc(file); if (valid < 0) return 3;
        size_t capacity = (size+page-1)/page*page;
        uint8_t *region = mmap(NULL, capacity+page, PROT_READ|PROT_WRITE, MAP_ANONYMOUS|MAP_PRIVATE, -1, 0);
        if (region==MAP_FAILED || mprotect(region+capacity,page,PROT_NONE)) return 4;
        inputs[i] = (struct input){region+capacity-size,size,valid!=0};
        if (fread(inputs[i].bytes,1,size,file)!=size) return 3;
    }
    if (fgetc(file)!=EOF || fclose(file)) return 3;
    for (size_t i=0; i<count; ++i)
        if (vive_valid_utf8(inputs[i].bytes,inputs[i].size)!=inputs[i].valid) return 5;
    unsigned expected=0, runs=strtoul(argv[2],NULL,10), warm=strtoul(argv[3],NULL,10);
    uint64_t size=0;
    for (size_t i=0;i<count;++i) { expected+=inputs[i].valid; size+=inputs[i].size; }
    for (unsigned i=0;i<warm;++i) if (validate(inputs,count)!=expected) return 5;
    struct rusage before,after;
    if (getrusage(RUSAGE_SELF,&before)) return 6;
    uint64_t wall=ns(CLOCK_MONOTONIC_RAW), cpu=ns(CLOCK_PROCESS_CPUTIME_ID);
    for (unsigned i=0;i<runs;++i) if (validate(inputs,count)!=expected) return 5;
    cpu=ns(CLOCK_PROCESS_CPUTIME_ID)-cpu; wall=ns(CLOCK_MONOTONIC_RAW)-wall;
    if (getrusage(RUSAGE_SELF,&after)) return 6;
    printf("{\"rows\":%u,\"bytes\":%" PRIu64 ",\"iterations\":%u,\"warmups\":%u,"
           "\"result\":\"%u\",\"voluntary\":%ld,\"involuntary\":%ld,"
           "\"cpu_ns\":%" PRIu64 ",\"wall_ns\":%" PRIu64 "}\n",count,size,runs,warm,runs,
           after.ru_nvcsw-before.ru_nvcsw,after.ru_nivcsw-before.ru_nivcsw,cpu,wall);
    for (size_t i=0; i<count; ++i) {
        size_t size = inputs[i].size, capacity = (size+page-1)/page*page;
        if (munmap(inputs[i].bytes+size-capacity,capacity+page)) return 4;
    }
    free(inputs);
    return 0;
}
