#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
bool vive_genesis_composite(const uint8_t*,size_t,uint64_t,const uint8_t*,size_t,
 const uint8_t*,size_t,const uint8_t*,size_t,const uint8_t*,size_t,uint8_t*,size_t,uint8_t*,size_t,uint64_t*);
int main(int argc,char **argv) {
    if(argc!=5) return 1;
    FILE *src=fopen(argv[1],"rb");
    uint8_t frames[72], work[128], output[512];
    if(!src||fread(frames,1,72,src)!=72||fclose(src)) return 2;
    memset(work,0x5a,sizeof work);memset(output,0xa5,sizeof output);
    const char version[]="bafyreicok2xv4moocyeueajixsk2wyvzwylhtxpmivnajo2qkaxkciorfi";
    uint64_t written=9999;
    bool ok=vive_genesis_composite((const uint8_t*)version,strlen(version),strtoul(argv[2],0,10),
         (const uint8_t*)"label",5,frames,36,(const uint8_t*)"a",1,frames+36,36,
         work,strtoul(argv[4],0,10),output,strtoul(argv[3],0,10),&written);
    printf("%d %llu\n",ok,(unsigned long long)written);
    fwrite(output,1,sizeof output,stdout);fwrite(work,1,sizeof work,stdout);
    return 0;
}
