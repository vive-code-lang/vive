/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_PICTURE_TABLES_H
#define VIVE_VVC_PICTURE_TABLES_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_vtab_ctu(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vtab_grid(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vtab_picture(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vtab_old_picture(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vtab_shifts(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vtab_ibc(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vtab_set_ibc(uint64_t, uint64_t);
bool ff_vive_vtab_table(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vtab_release(uint64_t, uint64_t);
bool ff_vive_vtab_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vtab_zero(uint64_t, uint64_t);
bool ff_vive_vtab_count(uint64_t, uint64_t *);
bool ff_vive_vtab_clear(uint64_t);
bool ff_vive_vtab_cus(uint64_t, uint64_t *);
bool ff_vive_vtab_free_ctu(uint64_t, uint64_t);
bool ff_vive_vtab_init_slices(uint64_t, uint64_t);
bool ff_vive_vtab_drop_pool(uint64_t, uint64_t);
bool ff_vive_vtab_new_pool(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vtab_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vtab_clear_sizes(uint64_t);
bool vive_vvc_table_prepare(uint64_t, uint64_t, uint64_t *);
bool vive_vvc_table_zero(uint64_t, uint64_t *);
bool vive_vvc_table_free(uint64_t);
bool ff_vive_vtab_bind_cus(uint64_t,uint64_t);
bool ff_vive_vtab_bind_slice(uint64_t,uint64_t);
bool ff_vive_vtab_bind_pixel(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool ff_vive_vtab_bind_ibc(uint64_t,uint64_t,uint64_t);
bool ff_vive_vtab_owner_count(uint64_t,uint64_t);
#endif
