#ifndef VIVE_SCRATCH_PROBES_H
#define VIVE_SCRATCH_PROBES_H

#include "runtime.h"
#include <stdlib.h>

void *probe_malloc(size_t);
void *probe_calloc(size_t, size_t);
void probe_free(void *);
bool probe_vive_restore(struct vive_row *, uint64_t *);
void probe_vive_forget_saved(struct vive_row *);
void probe_vive_dispose(struct vive_row *, size_t);

#endif
