/* Keep the input and output of the actual codec call intact while counting its returned decision. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <xmmintrin.h>
static unsigned calls[3][2];
static unsigned modes[4];

#define SCALAR(symbol, kind) \
extern bool __real_##symbol(uint64_t,uint64_t,uint64_t,uint64_t*,uint64_t*); \
extern __typeof__(__real_##symbol) __wrap_##symbol; \
bool __wrap_##symbol(uint64_t x, uint64_t width, uint64_t mode, uint64_t *result, uint64_t *note) { \
    unsigned state=_mm_getcsr(); \
    bool accepted=__real_##symbol(x,width,mode,result,note); \
    ++calls[kind][accepted]; \
    ++modes[((state>>15)&1) * 2 + ((state>>6)&1)]; \
    return accepted; }
SCALAR(vive_biquad_pcm_integer,0)
SCALAR(vive_biquad_pcm_machine,1)
#if TRACE_GATE
extern int __real_vbi_pcm_admitted(void);
extern __typeof__(__real_vbi_pcm_admitted) __wrap_vbi_pcm_admitted;
int __wrap_vbi_pcm_admitted(void)
{
    unsigned state=_mm_getcsr();
    int accepted=__real_vbi_pcm_admitted();
    ++calls[2][!!accepted];
    ++modes[((state>>15)&1)*2 + ((state>>6)&1)];
    return accepted;
}
#endif
__attribute__((destructor)) static void finish(void)
{
    fprintf(stderr,"vbi-scalar %u %u %u %u %u %u; mxcsr %u %u %u %u\n",calls[0][0],calls[0][1],calls[1][0],calls[1][1],calls[2][0],calls[2][1],modes[0],modes[1],modes[2],modes[3]);
}
