#ifndef VIVE_PLAY_RANGE_H
#define VIVE_PLAY_RANGE_H
#include <stdbool.h>
#include <stdint.h>
bool vive_play_event_range(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
/* Core decides packet admission in the stream clock. At exact equality it
 * asks for ffplay's original floating-point comparison, whose finite binary
 * rounding can include or exclude that packet. */
static inline bool play_in_range(uint64_t pts,uint64_t fn,uint64_t fd,uint64_t start,
                                 uint64_t duration,uint64_t *allowed) {
    uint64_t result;
    if(!vive_play_event_range(pts,fn,fd,start,duration,&result)) return false;
    if(result==2) {
        double time_base=(double)fd/(double)fn;
        result=(double)pts*time_base-(double)start/1000000.0 <= (double)duration/1000000.0;
    }
    *allowed=result;
    return true;
}
#endif
