#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_paired(uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*);
extern bool vive_roundtrip(uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*);
int main(int argc,char **argv) {
    if (argc != 3) return 2;
    uint64_t seed=strtoull(argv[1],NULL,10),flag=strtoull(argv[2],NULL,10),status,a,b;
    if (!vive_paired(0,flag,&status,&a,&b)) return 3;
    printf("%llu %llu %llu ",(unsigned long long)status,(unsigned long long)a,(unsigned long long)b);
    if (!vive_roundtrip(seed,flag,&status,&a,&b)) return 4;
    printf("%llu %llu %llu\n",(unsigned long long)status,(unsigned long long)a,(unsigned long long)b);
}
