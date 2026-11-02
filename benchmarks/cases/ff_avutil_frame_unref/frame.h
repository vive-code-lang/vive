/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef struct { uint32_t refs; uint8_t *data; uint64_t *released; } AvStorage;
typedef struct { AvStorage *storage; } AvView;
typedef struct {
    AvView *fixed[8], **extra, *hardware, *opaque;
    size_t count;
    void *side, *metadata, *private_data, *external_data, *layout;
    int format;
} AvFrameImage;
static inline void av_drop_view(AvView **slot) {
    AvView *old=*slot;
    if(!old) return;
    *slot=NULL;
    AvStorage *storage=old->storage;
    free(old);
    if(__atomic_fetch_sub(&storage->refs,1,__ATOMIC_ACQ_REL)==1) {
        ++*storage->released;free(storage->data);free(storage);
    }
}
static inline void av_drop_ptr(void **slot) {free(*slot);*slot=NULL;}
