/* Independent original-tape observer for the two documented Source value ABIs. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#if OUTPUTS == 4
extern bool vive_source(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
#define RESULTS &out[0],&out[1],&out[2],&out[3]
#else
extern bool vive_source(const uint8_t *,size_t,uint64_t *,uint64_t *);
#define RESULTS &out[0],&out[1]
#endif

static uint32_t little32(FILE *file) {
    uint8_t b[4];
    if (fread(b,1,4,file)!=4) exit(2);
    return (uint32_t)b[0]|(uint32_t)b[1]<<8|(uint32_t)b[2]<<16|(uint32_t)b[3]<<24;
}

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    FILE *file=fopen(argv[1],"rb");if (!file) return 2;
    uint32_t count=little32(file),accepted=0;
    for (uint32_t i=0;i<count;i++) {
        uint32_t length=little32(file),ok=little32(file),span=little32(file);
        uint32_t payload=little32(file),kind=little32(file);
        uint8_t *data=malloc(length ? length:1);
        if (!data || fread(data,1,length,file)!=length) return 2;
        uint64_t out[OUTPUTS];
        for (unsigned j=0;j<OUTPUTS;j++) out[j]=UINT64_MAX-j;
        if (!vive_source(data,length,RESULTS)) return 3;
#if OUTPUTS == 4
        if (out[0]!=(ok ? 1:0) || out[1]!=(ok ? span:0) ||
            out[2]!=(ok ? payload:0) || out[3]!=(ok ? kind:0)) return 1;
#else
        if (out[0]!=(ok ? 0:1) || out[1]!=(ok ? span:0)) return 1;
#endif
        accepted+=ok;
        free(data);
    }
    if (fgetc(file)!=EOF || fclose(file)) return 2;
    printf("%u %u %u\n",count,accepted,count-accepted);
    return 0;
}
