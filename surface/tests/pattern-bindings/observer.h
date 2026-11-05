#ifndef VIVE_PATTERN_BINDING_OBSERVER_H
#define VIVE_PATTERN_BINDING_OBSERVER_H
#include <stdbool.h>
#include <stdint.h>
/* Compile into the generated translation unit too: incompatible ABI must fail. */
extern bool vive_result(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
