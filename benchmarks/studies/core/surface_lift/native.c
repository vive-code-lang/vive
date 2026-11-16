// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef uint64_t word;
static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

/* Dispatch once, outside the hot loop. Each function has its actual C prototype. */
#define MEASURE(n, types, args) case n: {                                    \
    typedef bool (*function) types; function f = (function)symbol;           \
    for (size_t i = 0; i < calls; ++i) {                                    \
        const word *v = tape + (i & 255) * n; word out = 0;                  \
        bool ok = f args; sum += out ^ ok;                                   \
    } break; }
static word sample(void *symbol, unsigned arity, const word *tape, size_t calls, double *ns) {
    uint64_t start = now(), sum = 0;
    switch (arity) {
        MEASURE(0,(word*),(&out))
        MEASURE(1,(word,word*),(v[0],&out))
        MEASURE(2,(word,word,word*),(v[0],v[1],&out))
        MEASURE(3,(word,word,word,word*),(v[0],v[1],v[2],&out))
        MEASURE(4,(word,word,word,word,word*),(v[0],v[1],v[2],v[3],&out))
        MEASURE(5,(word,word,word,word,word,word*),(v[0],v[1],v[2],v[3],v[4],&out))
        MEASURE(6,(word,word,word,word,word,word,word*),(v[0],v[1],v[2],v[3],v[4],v[5],&out))
        MEASURE(7,(word,word,word,word,word,word,word,word*),(v[0],v[1],v[2],v[3],v[4],v[5],v[6],&out))
        default: abort();
    }
    *ns = (double)(now()-start) / calls;
    return sum;
}
int main(int argc, char **argv) {
    if (argc != 8) return 2;
    void *symbols[2];
    for (int i=0; i<2; ++i) {
        void *lib=dlopen(argv[1+i],RTLD_NOW|RTLD_LOCAL);
        if (!lib || !(symbols[i]=dlsym(lib,argv[3]))) return 1;
    }
    unsigned arity=(unsigned)strtoul(argv[4],NULL,10);
    unsigned rounds=(unsigned)strtoul(argv[6],NULL,10);
    size_t calls=strtoul(argv[7],NULL,10);
    word tape[256*7];
    FILE *file=fopen(argv[5],"rb");
    size_t size=256*(arity?arity:1);
    if (!file || arity>7 || fread(tape,sizeof(word),size,file)!=size) return 2;
    fclose(file);
    double ns[2]; word sums[2];
    for (unsigned k=0; k<=rounds; ++k) {
        unsigned first=(k^(k>>1))&1;
        sums[first]=sample(symbols[first],arity,tape,calls,&ns[first]);
        sums[1-first]=sample(symbols[1-first],arity,tape,calls,&ns[1-first]);
        if (sums[0]!=sums[1]) return 1;
        if (k) printf("%.6f %.6f\n",ns[0],ns[1]);
    }
    return 0;
}
