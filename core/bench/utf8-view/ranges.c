#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern bool vive_ranges(const uint8_t *p, size_t n, uint64_t rounds, uint64_t *out);

int main(int argc, char **argv) {
    assert(argc == 4);
    size_t n = strtoull(argv[1],NULL,10), shape = strtoull(argv[2],NULL,10);
    uint64_t rounds = strtoull(argv[3],NULL,10), h;
    uint8_t *p = malloc(n ? n : 1);
    assert(p);
    memset(p,'a',n);
    const uint8_t unit[] = {'a',0xc3,0xa9,0xe7,0x8c,0xab,'x','Z'};
    if (shape) for (size_t i = 0; i + sizeof unit <= n; i += sizeof unit) memcpy(p+i,unit,sizeof unit);
    assert(vive_ranges(p,n,rounds,&h));
    printf("%"PRIu64"\n",h);
    free(p);
}
