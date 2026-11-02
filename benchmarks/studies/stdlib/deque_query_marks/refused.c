#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

extern bool vive_query(unsigned char*, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t*);
bool query_meter(uint64_t active) { (void)active; return true; }

int main(void) {
    const uint64_t cases[][3] = {{17,18,24},{0,0,0},{0,0,8},{0,0,16}};
    for (unsigned i = 0; i < sizeof(cases)/sizeof(cases[0]); ++i) {
        uint64_t words[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
        uint64_t code = UINT64_MAX;
        bool accepted = vive_query((unsigned char*)words, cases[i][2], cases[i][0], cases[i][1], 2, 0, &code);
        printf("%u %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n", accepted,code,words[0],words[1],words[2]);
    }
}
