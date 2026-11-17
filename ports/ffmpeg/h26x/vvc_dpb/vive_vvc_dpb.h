/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DPB_H
#define VIVE_VVC_DPB_H
#include <stdbool.h>
#include <stdint.h>
bool ff_vdp_row(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vdp_unref(uint64_t, uint64_t, uint64_t);
bool ff_vdp_note(uint64_t, uint64_t, uint64_t);
bool ff_vdp_seq_set(uint64_t, uint64_t);
bool ff_vdp_pictures(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vdp_corrupt(uint64_t);
bool ff_vdp_retain(uint64_t, uint64_t, uint64_t *);
bool ff_vdp_ungrain(uint64_t);
bool ff_vdp_logged(uint64_t, uint64_t);
bool ff_vdp_duplicate(uint64_t, uint64_t);
bool ff_vdp_alloc(uint64_t, uint64_t *, uint64_t *);
bool ff_vdp_unit(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vdp_slice(uint64_t, uint64_t, uint64_t *);
bool ff_vdp_kind(uint64_t, uint64_t, uint64_t);
bool ff_vdp_crop(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vdp_commit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vive_vdp_ctb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vdp_mark(uint64_t, uint64_t, uint64_t *);
bool vive_vdp_find(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vdp_new(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                  uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vdp_bump(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vdp_output(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t *);
#endif
