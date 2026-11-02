#include "checked.h"

bool db_limit(const uint64_t *frame, size_t length, uint64_t *out) {
    return vive_limit_action(frame, length, out);
}

bool db_backward(const uint64_t *frame, size_t length, uint64_t *out) {
    return vive_backward_next(frame, length, out);
}

#ifdef TEST_POLICIES
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    const uint64_t words[] = {0, 1, 3, UINT64_MAX};
    const uint64_t sentinel = UINT64_C(0xd34dcafe);
    unsigned calls = 0;
    for (size_t n = 0; n <= 6; n++)
    for (unsigned b = 0; b < 3; b++)
    for (unsigned s = 0; s < 3; s++)
    for (unsigned i = 0; i < 4; i++)
    for (unsigned j = 0; j < 3; j++) {
        uint64_t frame[] = {b, s, words[i], words[(i+j)%4], j, 0};
        uint64_t out = sentinel;
        uint64_t limit = b && j >= s ? 0 : frame[3]+1 <= frame[2] ? 1 : 2;
        if (db_limit(frame,n,&out) != (n >= 5) || out != (n >= 5 ? limit : sentinel))
            return EXIT_FAILURE;
        calls++;
        bool admitted = n >= 4 && (!b || s <= 1);
        uint64_t step = !b ? (frame[2] == 0) : s == 1 || !frame[3] ? 3 : 2;
        out = sentinel;
        if (db_backward(frame,n,&out) != admitted || out != (admitted ? step : sentinel))
            return EXIT_FAILURE;
        calls++;
    }
    printf("%u\n",calls);
    return 0;
}
#endif
