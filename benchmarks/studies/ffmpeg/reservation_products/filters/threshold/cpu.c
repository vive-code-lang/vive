#include <stdio.h>

int main(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    printf("%d %d\n", !!__builtin_cpu_supports("avx"), !!__builtin_cpu_supports("avx2"));
    return 0;
#else
    fputs("the Nehalem control requires an x86 FFmpeg product\n",stderr);
    return 77;
#endif
}
