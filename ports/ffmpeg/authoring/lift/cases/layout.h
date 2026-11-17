#include <stdint.h>
struct Lanes {
    uint16_t words[2][4];
    uint32_t adjacent;
};

static unsigned lane(const struct Lanes *p, unsigned row, unsigned i)
{
    if (!p) return 17;
    return p->words[row][i];
}

static unsigned volatile_lane(volatile unsigned *p)
{
    return *p;
}

static void signed_results(int64_t a, int64_t b, int64_t *out)
{
    out[0] = a / b;
    out[1] = a % b;
}
