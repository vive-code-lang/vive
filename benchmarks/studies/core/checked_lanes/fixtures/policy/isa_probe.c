#include <cpuid.h>
#include <stdio.h>
int main(void) {
    unsigned a, b, c, d;
    __cpuid(1, a, b, c, d);
    printf("cpuid_fma=%u cpuid_avx=%u osxsave=%u usable_avx=%u builtin_fma=%u\n",
           (c>>12)&1,(c>>28)&1,(c>>27)&1,(unsigned)(__builtin_cpu_supports("avx")!=0),
           (unsigned)(__builtin_cpu_supports("fma")!=0));
}
