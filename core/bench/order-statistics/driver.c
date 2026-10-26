#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_word_trace(const uint8_t *,size_t,uint64_t,uint64_t,uint8_t *,size_t,uint64_t *);
extern bool tracked_order(const uint8_t *,size_t,uint64_t,uint64_t,uint8_t *,uint64_t *,unsigned *);

static uint8_t digit(char ch) { return ch <= '9' ? ch-'0' : ch-'a'+10; }

int main(void) {
    unsigned own, op, ids[1024];
    uint64_t nth, status;
    char hex[2049];
    uint8_t in[1024], out[1024];
    while (scanf("%u%u%"SCNu64"%2048s", &own,&op,&nth,hex) == 4) {
        size_t n = hex[0] == '-' ? 0 : strlen(hex)/2;
        for (size_t i = 0; i < n; ++i) in[i] = digit(hex[i*2])*16+digit(hex[i*2+1]);
        if (own) assert(tracked_order(in,n,op,nth,out,&status,ids));
        else assert(vive_word_trace(in,n,op,nth,out,n,&status));
        printf("%"PRIu64" ", status);
        if (!n) putchar('-');
        for (size_t i = 0; i < n; ++i) printf("%02x", out[i]);
        if (own)
            for (size_t i = 0; i < n; ++i) printf(" %u", ids[i]);
        putchar('\n');
    }
}
