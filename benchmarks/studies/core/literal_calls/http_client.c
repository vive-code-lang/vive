#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
bool vive_registry_probe(uint64_t,uint64_t,uint8_t*,size_t,uint64_t*);
int main(int argc,char **argv) {
    if (argc != 4) return 2;
    uint8_t out[512]; memset(out,0xa5,sizeof out);
    uint64_t written=9999;
    bool ok=vive_registry_probe(strtoul(argv[1],0,10),strtoul(argv[2],0,10),
        out,strtoul(argv[3],0,10),&written);
    printf("%d %llu\n",ok,(unsigned long long)written);
    fwrite(out,1,sizeof out,stdout);
    return 0;
}
