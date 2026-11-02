#ifndef HF_MEASURE_H
#define HF_MEASURE_H
#include <stdint.h>
#include <time.h>
enum HFSection { FRAME_D, FRAME_E, LENGTH_MODEL, CANONICAL, RUN_READ, RUN_WRITE, VLC_TABLE, JOINT_TABLE, TABLE_OTHER, ADAPT_STATE, ENTROPY_422, ENTROPY_GRAY, ENTROPY_PLANES, ENTROPY_BGR, PRED_LEFT, PRED_MEDIAN, PRED_PLANE, WORD_SWAP, PACKET_FINISH, HF_TOTAL };
typedef struct HFSpan { struct HFSpan *parent; uint64_t start, children; unsigned kind; int active; } HFSpan;
typedef struct HFAccum { uint64_t contacts, inclusive, exclusive; } HFAccum;
extern _Thread_local HFSpan *hf_top;
extern HFAccum hf_data[HF_TOTAL];
static inline uint64_t hf_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec; }
static inline void hf_open(HFSpan *s,unsigned kind) {
    s->active=(kind==FRAME_D || kind==FRAME_E || hf_top!=0);
    if(s->active) {s->parent=hf_top;s->kind=kind;s->children=0;hf_top=s;s->start=hf_ns();}
}
static inline void hf_close(HFSpan *s) {
    if(s->active) {uint64_t delta=hf_ns()-s->start;HFAccum *a=&hf_data[s->kind];a->contacts++;a->inclusive+=delta;a->exclusive+=delta-s->children;hf_top=s->parent;if(hf_top)hf_top->children+=delta;}
}
#define HF_ROOT(kind) HFSpan hf_scope_record __attribute__((cleanup(hf_close))); hf_open(&hf_scope_record,kind)
#if HF_MINIMAL
#define HF_SCOPE(kind) ((void)0)
#define HF_CALL(kind,expression) (expression)
#else
#define HF_SCOPE(kind) HF_ROOT(kind)
#define HF_CALL(kind,expression) __extension__ ({ HF_SCOPE(kind); (expression); })
#endif
#endif
