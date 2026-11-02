#include "checked.c"

bool PROVIDER(uint64_t value, uint64_t *out) {
    *out = value + 9;
    return value % 4 != 1;
}

int main(void) {
    for (uint64_t value = 0; value < 64; ++value) {
        uint64_t out = 4444;
        bool ok = vive_public_probe(value, &out);
        if (ok != (value % 4 != 1) || out != (ok ? value + 9 : 4444)) return 1;
    }
    return 0;
}
