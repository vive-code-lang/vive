/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "writer_actor.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef BW_FUNCTION
#define BW_FUNCTION vive_writer_run
#endif
#ifdef VALUE_ROOT
#ifndef BW_HEADER
#define BW_HEADER "vive_writer_run.h"
#endif
#include BW_HEADER
#ifndef BW_RESULT
#define BW_RESULT vive_writer_run_result
#endif
#ifndef BW_WORD
#define BW_WORD out_v0
#endif
#else
extern bool BW_FUNCTION(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif

static bool word(const char *s, uint64_t *out) {
    if (!*s || (s[0] == '0' && s[1])) return false;
    for (const char *p = s; *p; ++p) if (*p < '0' || *p > '9') return false;
    char *end; errno = 0;
    unsigned long long value = strtoull(s,&end,10);
    if (errno || *end || value > UINT64_MAX) return false;
    *out = (uint64_t)value; return true;
}
int main(int argc, char **argv) {
    uint64_t scenario, a, b, policy, guard;
    if (argc != 6 || !word(argv[1],&scenario) || scenario >= 9 ||
        !word(argv[2],&a) || !word(argv[3],&b) || !word(argv[4],&policy) || !word(argv[5],&guard)) return 2;
    bw_actor_begin((unsigned)scenario);
#ifdef VALUE_ROOT
    struct BW_RESULT result = BW_FUNCTION(a,b,policy,guard);
    bool ok = result.ok; uint64_t value = result.BW_WORD;
#else
    struct {
        volatile uint64_t before;
        uint64_t value;
        volatile uint64_t after;
    } output = {UINT64_C(1234605616436508552), UINT64_C(987654321),
                UINT64_C(9833440827789222417)};
    bool ok = BW_FUNCTION(a,b,policy,guard,&output.value);
    if (output.before != UINT64_C(1234605616436508552) ||
        output.after != UINT64_C(9833440827789222417)) return 5;
    uint64_t value = output.value;
#endif
    printf("{\"ok\":%s,\"words\":[",ok ? "true" : "false");
    if (ok) printf("%" PRIu64,value);
    printf("],\"raw_words\":[%" PRIu64 "],\"actor\":",value);
    bw_actor_report(); puts("}");
    return bw_actor_end() ? 0 : 4;
}
