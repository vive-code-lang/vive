#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static unsigned allocations, releases;
static bool deny;

void *observed_malloc(size_t n) {
    if (n != sizeof(uint64_t) || allocations++) abort();
    return deny ? NULL : malloc(n);
}

void *observed_calloc(size_t n, size_t width) {
    if (n * width != sizeof(uint64_t) || allocations++) abort();
    return deny ? NULL : calloc(n, width);
}

void *observed_realloc(void *old, size_t n) {
    if (old) abort();
    return observed_malloc(n);
}

void observed_free(void *p) {
    if (p) { ++releases; free(p); }
}

bool vive_scripted_stock(uint64_t, uint64_t *);
bool vive_scripted_refusal(uint64_t, uint64_t *);

int main(void) {
    const uint64_t input[] = {0, 7, UINT64_MAX};
    for (unsigned policy = 0; policy < 2; ++policy) {
        for (unsigned denied = 0; denied < 2; ++denied) {
            for (unsigned i = 0; i < sizeof input / sizeof *input; ++i) {
                uint64_t marker = UINT64_C(0xbadc0ffee);
                allocations = releases = 0;
                deny = denied;
                bool ok = (policy ? vive_scripted_refusal : vive_scripted_stock)(input[i], &marker);
                if (ok != (!policy && !deny) || marker != (ok ? 73 : UINT64_C(0xbadc0ffee)) ||
                    allocations != 1 || releases != !deny) return 1;
            }
        }
    }
    puts("12 native calls, including six actual allocator refusals");
}
