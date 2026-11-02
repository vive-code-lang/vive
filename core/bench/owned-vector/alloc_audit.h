#ifndef VIVE_ALLOC_AUDIT_H
#define VIVE_ALLOC_AUDIT_H

#include <stddef.h>

struct allocation_heap {
    size_t live_blocks;
    size_t live_requested_bytes;
    size_t live_usable_bytes;
    size_t peak_requested_bytes;
    size_t total_requested_bytes;
};

#ifdef __cplusplus
extern "C" {
#endif
void allocation_audit_begin(void);
void allocation_audit_end(void);
/* Available in the glibc observer built with OWNED_AUDIT_HEAP. */
struct allocation_heap allocation_audit_heap(void);
#ifdef __cplusplus
}
#endif

#endif
