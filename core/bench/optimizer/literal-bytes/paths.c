#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef bool read_fn(const uint8_t *, size_t, uint64_t *);
typedef bool write_fn(uint8_t *, size_t, uint64_t *);
read_fn vive_observe_word, vive_recover_length, vive_never_fits, vive_wav_stream_start;
write_fn vive_write_first, vive_md5_init;
bool vive_projected_header(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_png_file_header(const uint8_t *, size_t, uint64_t *, uint64_t *);

static size_t decode(char *s,uint8_t *p) {
    size_t n=0;
    if (!strcmp(s,"-")) return 0;
    for(char *b=strtok(s,","); b; b=strtok(NULL,",")) p[n++]=(uint8_t)strtoul(b,NULL,10);
    return n;
}
int main(int argc,char **argv) {
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *map=mmap(NULL,page*2,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(map!=MAP_FAILED && !mprotect(map,page,PROT_READ|PROT_WRITE));
    size_t calls=0;
    for(int f=1;f<argc;f++) {
        FILE *in=fopen(argv[f],"r"); assert(in);
        char name[40],data[512],words[60],after[512]; uint64_t start,count;
        while (fscanf(in,"%39s %511s %" SCNu64 " %" SCNu64 " %59s %511s",name,data,&start,&count,words,after)==6) {
            uint8_t before[128],expected[128]; size_t n=decode(data,before);
            assert(n==decode(after,expected));
            uint8_t *p=map+page-n; p[-1]=0xda; memcpy(p,before,n);
            const uint64_t sentinel=UINT64_C(0x213fabe09f92ce44);
            uint64_t a=sentinel,b=sentinel;
            bool ok;
            if(!strcmp(name,"projected_header")) ok=vive_projected_header(p,n,start,count,&a);
            else if(!strcmp(name,"observe_word")) ok=vive_observe_word(p,n,&a);
            else if(!strcmp(name,"recover_length")) ok=vive_recover_length(p,n,&a);
            else if(!strcmp(name,"write_first")) ok=vive_write_first(p,n,&a);
            else if(!strcmp(name,"never_fits")) ok=vive_never_fits(p,n,&a);
            else if(!strcmp(name,"wav_stream_start")) ok=vive_wav_stream_start(p,n,&a);
            else if(!strcmp(name,"png_file_header")) ok=vive_png_file_header(p,n,&a,&b);
            else { assert(!strcmp(name,"md5_init")); ok=vive_md5_init(p,n,&a); }
            bool valid=strcmp(words,"-")!=0; char *tail=NULL;
            assert(ok==valid && a==(valid?strtoull(words,&tail,10):sentinel));
            assert(b==(tail && *tail==','?strtoull(tail+1,NULL,10):sentinel));
            assert(!memcmp(p,expected,n) && p[-1]==0xda);
            calls++;
        }
        assert(feof(in)); fclose(in);
    }
    assert(!munmap(map,page*2)); printf("%zu guarded native executions matched\n",calls);
}
