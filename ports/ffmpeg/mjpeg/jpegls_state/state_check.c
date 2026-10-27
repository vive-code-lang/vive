/* Compare both registered entries with the original jpegls.o on complete state. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/jpegls.h"

void original_init(JLSState *s);
void original_reset(JLSState *s, int all);

static JLSState *guarded_state(void)
{
    size_t page = sysconf(_SC_PAGESIZE);
    size_t area = (sizeof(JLSState) + page - 1) / page * page;
    char *map = mmap(NULL, area + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(map != MAP_FAILED && !mprotect(map + page, area, PROT_READ | PROT_WRITE));
    return (JLSState *)(map + page + area - sizeof(JLSState));
}

int main(void)
{
    const int maxvals[] = {0, 1, 2, 3, 7, 15, 31, 63, 126, 127, 128, 129, 254, 255,
                           256, 4094, 4095, 4096, 65534, 65535};
    const int nears[] = {0, 1, 2, 3, 7, 15, 31, 127, 255};
    JLSState *original = guarded_state(), *checked = guarded_state();
    unsigned cases = 0;
    for (int depth = 2; depth <= 16; depth++)
    for (size_t m = 0; m < sizeof(maxvals)/sizeof(*maxvals); m++)
    for (size_t k = 0; k < sizeof(nears)/sizeof(*nears); k++)
    for (unsigned mask = 0; mask < 16; mask++)
    for (int all = 0; all <= 1; all++) {
        memset(original, 0xa5 ^ (cases & 31), sizeof(*original));
        original->bpp = depth;
        original->near = nears[k];
        original->maxval = maxvals[m];
        original->T1 = mask & 1 ? 1 + (cases % 251) : 0;
        original->T2 = mask & 2 ? 17 + (cases % 397) : 0;
        original->T3 = mask & 4 ? 41 + (cases % 1613) : 0;
        original->reset = mask & 8 ? 1 + (cases % 255) : 0;
        memcpy(checked, original, sizeof(*original));
        original_reset(original, all);
        ff_jpegls_reset_coding_parameters(checked, all);
        if (memcmp(original, checked, sizeof(*original))) {
            fprintf(stderr, "reset differs for depth %d, max %d, near %d, mask %u, all %d\n",
                    depth, maxvals[m], nears[k], mask, all);
            return 1;
        }
        original_init(original);
        ff_jpegls_init_state(checked);
        if (memcmp(original, checked, sizeof(*original))) {
            fprintf(stderr, "init differs for depth %d, max %d, near %d, mask %u, all %d\n",
                    depth, maxvals[m], nears[k], mask, all);
            return 1;
        }
        cases++;
    }
    printf("%u %zu %llu\n", cases, sizeof(*original),
           2ULL * cases * sizeof(*original));
    return 0;
}
