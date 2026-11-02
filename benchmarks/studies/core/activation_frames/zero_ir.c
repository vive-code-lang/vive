#include <assert.h>
#include <dlfcn.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>

int main(int argc, char **argv) {
    assert(argc == 4);
    void *library = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    assert(library);
    bool (*call)(uint64_t, uint64_t *) = dlsym(library, argv[2]);
    uint64_t calls = strtoull(argv[3], NULL, 10), value = 0, sum = 0;
    assert(call && call(0, &value) && value == 5);
    CALLGRIND_START_INSTRUMENTATION;
    for (uint64_t i = 0; i < calls; ++i) {
        if (!call(0, &value)) return 2;
        sum += value;
    }
    CALLGRIND_DUMP_STATS_AT("zero activation calls");
    CALLGRIND_STOP_INSTRUMENTATION;
    assert(sum == 5 * calls);
    printf("%llu\n", (unsigned long long)sum);
    dlclose(library);
    return 0;
}
