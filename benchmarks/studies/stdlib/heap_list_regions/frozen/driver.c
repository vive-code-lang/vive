#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#if HEAP
extern bool ENTRY(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#else
extern bool ENTRY(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
extern bool queue_mark(uint64_t);
#if OWNERS
extern void owner_begin(void);
extern void owner_print(void);
#else
extern uint64_t queue_clock_ns(void);
#endif

static uint64_t execute(const uint64_t *args) {
    uint64_t value = 0;
#if HEAP
    bool ok = ENTRY(args[0], args[1], args[2], args[3], &value);
#else
    bool ok = ENTRY(args[0], args[1], args[2], &value);
#endif
    assert(ok);
    return value;
}

int main(int argc, char **argv) {
    uint64_t args[4] = {0};
    const size_t arity = HEAP ? 4 : 3;
    if (argc == 1) {
        while (scanf("%" SCNu64, &args[0]) == 1) {
            for (size_t i = 1; i < arity; ++i) assert(scanf("%" SCNu64, &args[i]) == 1);
#if OWNERS
            owner_begin();
#if HEAP
            queue_mark(1);
#endif
#endif
            uint64_t value = execute(args);
#if OWNERS
#if HEAP
            queue_mark(0);
#endif
            owner_print();
#endif
            printf("%" PRIu64 "\n", value);
        }
        return 0;
    }
#if !OWNERS
    assert(argc == (int)arity + 2);
    for (size_t i = 0; i < arity; ++i) args[i] = strtoull(argv[i + 1], NULL, 10);
    uint64_t calls = strtoull(argv[arity + 1], NULL, 10);
    uint64_t sum = 0, ns = 0;
    execute(args);
#if HEAP
    queue_mark(1);
#endif
    for (uint64_t i = 0; i < calls; ++i) {
        sum += execute(args);
#if !HEAP
        ns += queue_clock_ns();
#endif
    }
#if HEAP
    queue_mark(0);
    ns = queue_clock_ns();
#endif
    printf("%" PRIu64 " %" PRIu64 "\n", sum, ns);
#endif
}
