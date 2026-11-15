#include "client.h"

static int controls(void) {
    uint64_t backing[] = {UINT64_MAX,8,8,13,0};
    struct vive_bounds_result b = vive_bounds(backing + 1, 3, 8);
    if (!b.ok || b.out_v0 != 1 || b.out_v1 != 0 || b.out_v2 != 2) return 1;
    b = vive_bounds(backing + 1, 3, 11);
    if (!b.ok || b.out_v0 != 0 || b.out_v1 != 2 || b.out_v2 != 2) return 1;
    b = vive_bounds(NULL, 0, UINT64_MAX);
    if (!b.ok || b.out_v0 != 0 || b.out_v1 != 0 || b.out_v2 != 0) return 1;
    return memcmp(backing, (uint64_t[]){UINT64_MAX,8,8,13,0}, sizeof backing) != 0;
}

static uint64_t work(Input data, int route) {
    (void)route;
    const uint64_t *words = (const uint64_t *)data.data;
    size_t length = words[0], count = words[1];
    const uint64_t *table = words + 2, *query = table + length;
    uint64_t digest = UINT64_C(1469598103934665603);
    for (size_t i=0; i<count; i++, query += 3) {
        const uint64_t *keys = table + query[0];
        size_t n = query[1] - query[0];
        struct vive_bounds_result b = vive_bounds(keys, n, query[2]);
        struct vive_lower_result lo = vive_lower(keys, n, query[2]);
        struct vive_upper_result hi = vive_upper(keys, n, query[2]);
        if (!b.ok || !lo.ok || !hi.ok) exit(1);
        digest = mix(mix(mix(digest, b.out_v0), b.out_v1), b.out_v2);
        digest = mix(mix(digest, lo.out_v0), hi.out_v0);
    }
    return digest;
}
