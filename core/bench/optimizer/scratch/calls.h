#ifndef VIVE_SCRATCH_PROBES_H
#define VIVE_SCRATCH_PROBES_H

#include "runtime.h"
#include <stdlib.h>

void *probe_malloc(size_t);
void *probe_calloc(size_t, size_t);
void probe_free(void *);
bool probe_vv_rt_restore(struct vive_row *, uint64_t *);
void probe_vv_rt_forget_saved(struct vive_row *);
void probe_vv_rt_dispose(struct vive_row *, size_t);

#endif
