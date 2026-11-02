/* Set and read back the worker's MXCSR around the actual FFTools main. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <xmmintrin.h>

extern int __real_main(int, char **);
extern __typeof__(__real_main) __wrap_main;
int __wrap_main(int argc, char **argv)
{
    const char *mode = getenv("VBI_FTZ");
    if (!mode || (strcmp(mode, "0") && strcmp(mode, "1"))) return 2;
    unsigned before = _mm_getcsr();
    unsigned requested = (before & ~((1u << 15) | (1u << 6))) | (unsigned)(mode[0] - '0') << 15;
    _mm_setcsr(requested);
    unsigned observed = _mm_getcsr();
    fprintf(stderr, "vbi-mxcsr %08x %08x %08x\n", before, requested, observed);
    if (observed != requested) return 78;
    int ret = __real_main(argc, argv);
    unsigned end = _mm_getcsr();
    fprintf(stderr, "vbi-mxcsr-exit %08x\n", end);
    return ret;
}
