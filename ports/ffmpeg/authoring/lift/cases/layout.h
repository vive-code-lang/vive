#include <stdint.h>
struct Lanes {
    uint16_t words[4];
    uint32_t adjacent;
};

static unsigned lane(const struct Lanes *p, unsigned i)
{
    if (!p) return 17;
    return p->words[i];
}

static unsigned volatile_lane(volatile unsigned *p)
{
    return *p;
}
