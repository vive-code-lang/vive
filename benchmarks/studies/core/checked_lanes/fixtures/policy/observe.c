#include <errno.h>
#include <fenv.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <xmmintrin.h>

typedef bool map_fn(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,
                    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
struct observation { unsigned ok, mxcsr, x87, exceptions; int error; };
void observe(map_fn *f,const uint8_t *a,size_t an,const uint8_t *b,size_t bn,uint8_t *out,size_t n,
             uint64_t count,uint64_t scale,uint64_t gain,uint64_t bias,uint64_t gate,unsigned mode,struct observation *result) {
    fenv_t saved;
    fegetenv(&saved);
    const int rounds[]={FE_TONEAREST,FE_TOWARDZERO,FE_DOWNWARD,FE_UPWARD};
    fesetround(rounds[mode&3]); feclearexcept(FE_ALL_EXCEPT);
    if (mode & 4) feraiseexcept(FE_DIVBYZERO);
    if (mode & 8) _mm_setcsr(_mm_getcsr()|0x8040);
    else _mm_setcsr(_mm_getcsr()&~0x8040u);
    errno=72;
    result->ok=f(a,an,b,bn,out,n,count,scale,gain,bias,gate);
    result->error=errno; result->mxcsr=_mm_getcsr();
    unsigned short status;
    __asm__ volatile("fnstsw %0":"=am"(status));
    result->x87=status&0x3f; result->exceptions=fetestexcept(FE_ALL_EXCEPT);
    fesetenv(&saved);
}
