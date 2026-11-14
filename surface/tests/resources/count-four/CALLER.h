#ifndef VIVE_COUNT409_CALLER_H
#define VIVE_COUNT409_CALLER_H

#include "../stack-four/CALLER.h"

/* Authored two-word caller contract; force-include for generated C and shim. */
bool vive_count409_run(uint64_t limit, uint64_t mode,
                       uint64_t *tag, uint64_t *payload);

#endif
