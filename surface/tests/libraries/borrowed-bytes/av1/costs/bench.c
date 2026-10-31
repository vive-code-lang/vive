/* The original literal tape is checked before the timed complete-call loop. */
#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_source(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
struct row { size_t length; uint8_t *bytes; uint64_t words[4]; };

static uint32_t word(FILE *file) {
    uint8_t b[4];
    if (fread(b,1,4,file)!=4) exit(2);
    return (uint32_t)b[0]|(uint32_t)b[1]<<8|(uint32_t)b[2]<<16|(uint32_t)b[3]<<24;
}
static uint64_t now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC,&ts)) exit(2);
    return (uint64_t)ts.tv_sec*UINT64_C(1000000000)+(uint64_t)ts.tv_nsec;
}
int main(int argc,char **argv) {
    if (argc!=3) return 2;
    char *end; unsigned long repeats=strtoul(argv[2],&end,10);
    if (*end || repeats<1 || repeats>100000) return 2;
    FILE *file=fopen(argv[1],"rb"); if (!file) return 2;
    uint32_t count=word(file);
    if (!count || count>100000) return 2;
    struct row *rows=calloc(count,sizeof *rows); if (!rows) return 2;
    uint64_t expected=0;
    for (uint32_t i=0;i<count;i++) {
        struct row *r=&rows[i];r->length=word(file);
        uint32_t ok=word(file),span=word(file),payload=word(file),kind=word(file);
        if (ok>1 || r->length>65536) return 2;
        r->bytes=malloc(r->length ? r->length:1);
        if (!r->bytes || fread(r->bytes,1,r->length,file)!=r->length) return 2;
        r->words[0]=ok;r->words[1]=ok?span:0;r->words[2]=ok?payload:0;r->words[3]=ok?kind:0;
        uint64_t out[4];
        if (!vive_source(r->bytes,r->length,&out[0],&out[1],&out[2],&out[3])) return 1;
        for (unsigned j=0;j<4;j++) { if (out[j]!=r->words[j]) return 1; expected+=out[j]; }
    }
    if (fgetc(file)!=EOF || fclose(file)) return 2;
    uint64_t checksum=0,begin=now();
    for (unsigned long n=0;n<repeats;n++) for (uint32_t i=0;i<count;i++) {
        struct row *r=&rows[i];uint64_t out[4];
        if (!vive_source(r->bytes,r->length,&out[0],&out[1],&out[2],&out[3])) return 1;
        checksum+=out[0]+out[1]+out[2]+out[3];
    }
    uint64_t elapsed=now()-begin;
    if (checksum!=expected*repeats) return 1;
    printf("{\"cases\":%u,\"calls\":%llu,\"nanoseconds\":%llu,\"checksum\":%llu}\n",
        count,(unsigned long long)count*repeats,(unsigned long long)elapsed,(unsigned long long)checksum);
    for (uint32_t i=0;i<count;i++) free(rows[i].bytes);
    free(rows);return 0;
}
