#include <inttypes.h>
#include <stdio.h>

extern uint64_t CASE(uint64_t n);

int main(int argc, char **argv) {
    (void)argv;
    printf("%" PRIu64 "\n", CASE(argc > 1 ? 65536 : 32));
    return 0;
}
