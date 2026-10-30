#include "unit.c"
#include <inttypes.h>
#include <stdio.h>

static size_t decode(const char *s, uint8_t *out) {
    if (*s == '-') return 0;
    size_t n = strlen(s) / 2;
    for (size_t i = 0; i < n; ++i) {
        char pair[3] = {s[2*i], s[2*i+1], 0};
        out[i] = (uint8_t)strtoul(pair, NULL, 16);
    }
    return n;
}
int main(void) {
    char ka[2049],qa[2049];
    uint8_t keys[1024], queries[1024];
    while (scanf("%2048s %2048s",ka,qa)==2) {
        size_t n=decode(ka,keys), q=decode(qa,queries);
        size_t cap=2*n+16*q+9*(n<256?n:256);
        uint8_t *bytes=malloc(cap+2);
        memset(bytes,165,cap+2);
        uint64_t size=UINT64_MAX;
        bool ok=vive_octet_collections(keys,n,queries,q,bytes+1,cap,&size);
        if(!ok || size>cap || bytes[0]!=165) return 1;
        printf("%" PRIu64 " ",size);
        for (size_t i=0;i<size;++i) printf("%02x",bytes[i+1]);
        for (size_t i=size+1;i<cap+2;++i) if (bytes[i]!=165) return 2;
        puts("");
        free(bytes);
    }
    return ferror(stdin);
}
