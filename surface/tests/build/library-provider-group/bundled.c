#include "vive.h"
#include <stdint.h>

int main(void) {
    uint8_t text[] = {0xc2, 0x80};
    struct vive_valid_result v = vive_valid(text, 2);
    if (!v.ok || !v.out_v0) return 1;
    v = vive_valid(text, 1);
    if (!v.ok || v.out_v0) return 2;
    struct vive_equal_result e = vive_equal(text, 2, text, 2);
    if (!e.ok || !e.out_v0) return 3;
    e = vive_equal(text, 2, text, 1);
    if (!e.ok || e.out_v0) return 4;
    return 0;
}
