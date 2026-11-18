/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Input-only actual-byte/thread observer. No expected result table. */
#include "linux_launch_actor.h"
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "unit.c"

static uint64_t word(const char *text) {
    char *end = NULL;
    errno = 0;
    unsigned long long value = strtoull(text, &end, 10);
    assert(!errno && end && !*end && text[0] && text[0]!='-');
    return (uint64_t)value;
}

int main(int argc,char **argv) {
    if (argc!=8 || (strcmp(argv[1],"admit") && strcmp(argv[1],"refuse"))) return 2;
    uint8_t data[68];
    memset(data,0xa5,sizeof data);
    size_t n=0;
    if (strcmp(argv[2],"-")) {
        char *at=strtok(argv[2],",");
        while (at) {
            uint64_t value=word(at);
            assert(value<256 && n<64);
            data[2+n++]=(uint8_t)value;
            at=strtok(NULL,",");
        }
    }
    data[0]=165;data[1]=195;data[2+n]=90;data[3+n]=60;
    uint64_t outputs[2]={987654321,987654322};
    launch_actor_begin(strcmp(argv[1],"refuse")==0);
    bool ok=vive_pointer(n ? data+2 : NULL,n,word(argv[3]),word(argv[4]),word(argv[5]),word(argv[6]),word(argv[7]),outputs,outputs+1);
    struct launch_observation events=launch_actor_read();
    bool canaries=data[0]==165 && data[1]==195 && data[2+n]==90 && data[3+n]==60;
    if (!ok) assert(outputs[0]==987654321 && outputs[1]==987654322);
    printf("{\"native_ok\":%s,\"words\":[",ok ? "true" : "false");
    if (ok) printf("%" PRIu64 ",%" PRIu64,outputs[0],outputs[1]);
    printf("],\"raw_words\":[%" PRIu64 ",%" PRIu64 "],\"final_bytes\":[",outputs[0],outputs[1]);
    for (size_t i=0;i<n;++i) printf("%s%u",i ? "," : "",(unsigned)data[2+i]);
    printf("],\"canaries_unchanged\":%s,\"child\":{\"attempts\":%u,\"starts\":%u,\"enters\":%u,\"returns\":%u,\"joins\":%u,\"create_status\":%d}}\n",canaries ? "true" : "false",events.attempts,events.starts,events.enters,events.returns,events.joins,events.create_status);
    assert(canaries);
    return 0;
}
