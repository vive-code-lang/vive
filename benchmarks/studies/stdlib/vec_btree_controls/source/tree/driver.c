#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>
__attribute__((noinline)) void tree_start(void) { CALLGRIND_TOGGLE_COLLECT; }
__attribute__((noinline)) void tree_stop(void) { CALLGRIND_TOGGLE_COLLECT; }
bool append_clock_begin(uint64_t mark) { (void)mark; tree_start(); return true; }
bool append_clock_end(uint64_t mark) { (void)mark; tree_stop(); return true; }
extern bool vive_measure_map(uint64_t,uint64_t,uint64_t,uint64_t*);
extern bool vive_measure_set(uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char **argv) {
    if (argc!=5) return 2;
    uint64_t n=strtoull(argv[1],0,10),m=strtoull(argv[2],0,10),s=strtoull(argv[3],0,10),which=strtoull(argv[4],0,10),h=0;
    if (!(which?vive_measure_set(n,m,s,&h):vive_measure_map(n,m,s,&h))) return 1;
    printf("%" PRIu64 "\n",h); return 0;
}
