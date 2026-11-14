#ifndef VIVE_STACK408_PROVIDERS_H
#define VIVE_STACK408_PROVIDERS_H

#include <stdbool.h>
#include <stdint.h>

/* Authored contract from library.vive and Core's word-input/output ABI.
 * Force-include for generated C and observer C so incompatible types reject. */
bool vstack408_a(uint64_t *handle, uint64_t *data);
bool vstack408_b(uint64_t *handle, uint64_t *data);
bool vstack408_c(uint64_t *handle, uint64_t *data);
bool vstack408_d(uint64_t *handle, uint64_t *data);
bool vstack408_read(uint64_t handle, uint64_t *data);
bool vstack408_finish(uint64_t handle, uint64_t *data);

#endif
