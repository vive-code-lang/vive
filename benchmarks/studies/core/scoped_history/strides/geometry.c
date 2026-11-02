// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef uint64_t W;
extern W relation(W,W,W,W,W,W,W,W);
static W now(void) {struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (W)t.tv_sec*1000000000ull+t.tv_nsec;}
int main(int argc,char**argv) {
    size_t reps=strtoull(argv[1],0,10);W args[16][8],sum=0;
    for(unsigned j=0;j<16;j++) {
        for(unsigned k=0;k<8;k++)args[j][k]=strtoull(argv[k+2],0,10);
        args[j][0]+=j%4;args[j][4]+=j%4;
    }
    W begin=now();
    for(size_t i=0;i<reps;i++){W *x=args[i&15];sum+=relation(x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7]);}
    printf("%" PRIu64 " %zu %" PRIu64 "\n",now()-begin,reps,sum);
}
