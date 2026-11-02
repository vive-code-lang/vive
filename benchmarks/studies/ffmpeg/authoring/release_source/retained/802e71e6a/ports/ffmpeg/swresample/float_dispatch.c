/* Select between two compilations of the same checked Vive export. */
#include "vive_swr.h"

#define SWR_FLOAT_ARGS const uint8_t *src, size_t ns, const uint8_t *bank, size_t nb, \
    uint8_t *dst, size_t nd, uint64_t n, uint64_t taps, uint64_t stride, uint64_t phases, \
    uint64_t phase, uint64_t fraction, uint64_t denominator, uint64_t step, uint64_t remainder, \
    uint64_t linear, uint64_t big, uint64_t unit, uint64_t profile, \
    uint64_t *used, uint64_t *next, uint64_t *tail

typedef bool SwrFloatKernel(SWR_FLOAT_ARGS);
SwrFloatKernel swr_float_portable, swr_float_fma3;

bool vive_swr_fir_float(SWR_FLOAT_ARGS)
{
    SwrFloatKernel *kernel = profile == VIVE_SWR_FMA3 && __builtin_cpu_supports("fma")
        ? swr_float_fma3 : swr_float_portable;
    return kernel(src,ns,bank,nb,dst,nd,n,taps,stride,phases,phase,fraction,denominator,step,remainder,
                  linear,big,unit,profile,used,next,tail);
}
