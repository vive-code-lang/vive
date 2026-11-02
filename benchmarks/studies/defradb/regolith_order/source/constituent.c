#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>

extern bool vive_cmp(const uint8_t*,size_t,const uint8_t*,size_t,uint64_t*);
struct pair { const uint8_t *a,*b; size_t n,m; uint64_t expected; };
int main(int argc,char **argv) {
    if(argc!=2)return 1;
    FILE *f=fopen(argv[1],"rb");if(!f || fseek(f,0,SEEK_END))return 2;
    size_t size=ftell(f);rewind(f);
    uint8_t *bytes=malloc(size);if(!bytes || fread(bytes,1,size,f)!=size)return 3;fclose(f);
    struct pair *pairs=calloc(size/10+1,sizeof(*pairs));uint64_t *out=calloc(size/10+1,sizeof(*out));
    size_t count=0;
    for(size_t i=0;i<size;) {
        if(size-i<10)return 4;
        uint32_t n,m;memcpy(&n,bytes+i+2,4);memcpy(&m,bytes+i+6,4);
        unsigned o=bytes[i+1];i+=10;
        if(n>size-i || m>size-i-n || o>2)return 5;
        pairs[count++]=(struct pair){bytes+i,bytes+i+n,n,m,o};i+=n+m;
    }
    for(unsigned pass=0;pass<2;++pass) {
        if(pass){CALLGRIND_ZERO_STATS;CALLGRIND_START_INSTRUMENTATION;}
        for(size_t i=0;i<count;++i) {
            const struct pair *p=pairs+i;
            if(!vive_cmp(p->a,p->n,p->b,p->m,out+i))return 6;
        }
        if(pass){CALLGRIND_STOP_INSTRUMENTATION;}
        for(size_t i=0;i<count;++i)if(out[i]!=pairs[i].expected)return 7;
    }
    printf("%zu exact original comparisons\n",count);
    free(out);free(pairs);free(bytes);
}
