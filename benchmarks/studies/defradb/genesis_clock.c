// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include "cli.h"
#include <assert.h>
#include <time.h>

static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    size_t mode = strtoul(argv[1], NULL, 10), calls = strtoul(argv[2], NULL, 10);
    const size_t count = mode == 3 ? 2 : mode;
    const uint8_t version[] = "bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq";
    uint8_t data[512], a[512], b[512], parent[512], work[208], id[151];
    memset(data,0xad,sizeof data); memset(a,0xad,sizeof a); memset(b,0xad,sizeof b);
    memset(parent,0xad,sizeof parent); memset(work,0xad,sizeof work); memset(id,0xad,sizeof id);
    uint64_t alen=UINT64_MAX, blen=UINT64_MAX, plen=UINT64_MAX, digest=0;
    uint64_t start=now();
    for (size_t i=0;i<calls;++i) {
        bool ok=vive_document_genesis(version,sizeof version-1,count,
            (const uint8_t *)"name",4,VIVE_GENESIS_STRING,0,(const uint8_t *)"John",4,
            (const uint8_t *)"age",3,VIVE_GENESIS_INT,27,NULL,0,
            data,sizeof data,a,sizeof a,b,sizeof b,parent,sizeof parent,
            work,sizeof work,id,sizeof id-(mode==3),&alen,&blen,&plen);
        digest=33*digest+17*ok+alen+blen+plen+id[0];
    }
    uint64_t elapsed=now()-start;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",elapsed,digest,alen,blen,plen);
    hex(a,sizeof a); putchar('\n'); hex(b,sizeof b); putchar('\n'); hex(parent,sizeof parent); putchar('\n');
    hex(id,sizeof id); putchar('\n');
}
