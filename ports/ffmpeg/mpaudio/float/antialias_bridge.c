/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>

/* Region emitter entries take raw words, return int status and check the
 * calling thread's floating environment. The trusted Core leaf returns bool. */
int mp3_aa_arm_low(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
int mp3_aa_arm_high(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);

bool vive_mp3_aa_pair(uint64_t x,uint64_t y,uint64_t cs,uint64_t ca,uint64_t *low,uint64_t *high) {
    uint64_t l,h;
    if (!mp3_aa_arm_low(x,y,cs,ca,&l) || !mp3_aa_arm_high(x,y,cs,ca,&h)) return false;
    *low=l;
    *high=h;
    return true;
}
