#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
extern uint64_t elapsed,markers,search_clock_run(unsigned int,size_t,size_t);
int main(int argc,char **argv) {
    assert(argc==3);
    size_t c=strtoull(argv[1],NULL,10),reps=strtoull(argv[2],NULL,10);
    uint64_t sum=search_clock_run(ROLE,c,reps);
    assert(markers==reps);
    printf("%" PRIu64 " %" PRIu64 "\n",sum,elapsed ? elapsed:markers);
    return 0;
}
