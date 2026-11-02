/* The checked module receives only these four foreign functions. */
#include "vive_core.h"
bool vive_provider_publish(vv_buffer, uint64_t, uint64_t *);
bool vive_provider_cancel(uint64_t);
bool vive_provider_ack(uint64_t);
bool vive_provider_target(uint64_t, vv_buffer *, uint64_t *, uint64_t *);
