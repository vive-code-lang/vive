#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_retained(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char** argv) {
    if(argc!=7)return 2;
    uint64_t x[6],h=0;
    for(int i=0;i<6;++i)x[i]=strtoull(argv[i+1],NULL,10);
    if(!vive_retained(x[0],x[1],x[2],x[3],x[4],x[5],&h))return 1;
    printf("%" PRIu64 "\n",h);
}