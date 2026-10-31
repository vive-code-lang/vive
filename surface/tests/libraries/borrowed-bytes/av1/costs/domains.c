/* Independent domain/trap observer, with literal expectations. */
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

extern bool vive_source(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);

int main(void) {
    for (uint8_t code=0;code<6;code++) {
        uint64_t tag=101,span=102,payload=103,kind=104;
        bool ok=vive_source(&code,1,&tag,&span,&payload,&kind);
        if (code<4) {
            if (ok || tag!=101 || span!=102 || payload!=103 || kind!=104) return 1;
        } else if (code==4) {
            if (!ok || tag || span || payload || kind) return 1;
        } else if (!ok || tag!=1 || span!=5 || payload!=3 || kind!=1) return 1;
    }
    puts("6 domain/publication controls");
    return 0;
}
