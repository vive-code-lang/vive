#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_aux_first(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);

#ifdef FULL_SCAN
extern bool vive_aux_scan(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,
                          uint64_t *,uint64_t *,uint64_t *);
#endif

static uint8_t *decode(const char *s,size_t *size) {
    *size=!strcmp(s,"-")?0:strlen(s)/2;
    uint8_t *p=malloc(*size+1);
    assert(p);
    for (size_t i=0;i<*size;++i) {
        unsigned x;
        assert(sscanf(s+2*i,"%2x",&x)==1);
        p[i]=(uint8_t)x;
    }
    return p;
}

int main(void) {
    char *line=NULL;
    size_t room=0;
    while (getline(&line,&room,stdin)>=0) {
        size_t n,m;
        uint8_t *rows=decode(strtok(line," "),&n);
        uint8_t *prefix=decode(strtok(NULL," "),&m);
        uint64_t tag=strtoull(strtok(NULL," "),NULL,10);
        size_t cap=strtoull(strtok(NULL," "),NULL,10);
        uint8_t *out=malloc(cap+1);
        assert(out);
        memset(out,0xa5,cap+1);
        uint64_t written=UINT64_MAX;
#ifdef FULL_SCAN
        uint64_t fail_at=strtoull(strtok(NULL," "),NULL,10), status=UINT64_MAX, calls=UINT64_MAX;
        bool ok=vive_aux_scan(rows,n,prefix,m,out,cap,tag,fail_at,&status,&written,&calls);
        if (ok) printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " ",status,calls,written);
        else assert(status==UINT64_MAX && calls==UINT64_MAX);
#else
        bool ok=vive_aux_first(rows,n,prefix,m,out,cap,tag,&written);
#endif
        if (!ok) {
            assert(written==UINT64_MAX);
            written=0;
            puts("ERR");
        } else if (!written) puts("-");
        else {
            assert(written<=cap);
            for (size_t i=0;i<written;++i) printf("%02x",out[i]);
            putchar('\n');
        }
        for (size_t i=written;i<=cap;++i) assert(out[i]==0xa5);
        free(out);free(prefix);free(rows);
    }
    free(line);
}
