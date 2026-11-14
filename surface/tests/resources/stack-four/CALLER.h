#ifndef VIVE_STACK408_CALLER_H
#define VIVE_STACK408_CALLER_H

#include <stdbool.h>
#include <stdint.h>

/* Authored caller contract; force-include when compiling the generated export. */
bool vive_stack408_run3(uint64_t flow, uint64_t value,
                        uint64_t *tag, uint64_t *payload);
bool vive_stack408_run4(uint64_t flow, uint64_t value,
                        uint64_t *tag, uint64_t *payload);

#endif
