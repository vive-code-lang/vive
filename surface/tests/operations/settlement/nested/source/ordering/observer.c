#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "generated.c"

int main(void) {
    uint64_t first = 17, second = 29;
    bool ok = vive_order_observe(&first, &second);
    printf("{\"ok\":%s,\"words\":[%" PRIu64 ",%" PRIu64 "]}\n",
           ok ? "true" : "false", first, second);
    return 0;
}
