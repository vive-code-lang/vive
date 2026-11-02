#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_map_cost(uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char**argv) {
    uint64_t value=0;
    if(argc!=4 || !vive_map_cost(strtoull(argv[1],0,10),strtoull(argv[2],0,10),strtoull(argv[3],0,10),&value))return 1;
    printf("%"PRIu64"\n",value);return 0;
}
