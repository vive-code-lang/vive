/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_CTU_DRIVER_H
#define VIVE_VVC_CTU_DRIVER_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vvc_ctu_decode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_neighbours(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vvc_ctu_qp(const uint8_t *p0, size_t n0, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_ctu_release(uint64_t);
bool vive_vvc_ctu_rice_initial(uint8_t *p0, size_t n0, uint64_t, uint64_t, uint64_t);
bool vive_vvc_cu_neighbours(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

bool ff_vive_vcd_alf(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcd_bind(uint64_t, uint64_t);
bool ff_vive_vcd_cabac(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vcd_deblock(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcd_dependencies(uint64_t, uint64_t);
bool ff_vive_vcd_drop_cu(uint64_t);
bool ff_vive_vcd_drop_tu(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcd_dual(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcd_first(uint64_t, uint64_t *);
bool ff_vive_vcd_history(uint64_t, uint64_t);
bool ff_vive_vcd_layout(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vcd_neighbours(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vcd_offsets(uint64_t);
bool ff_vive_vcd_sao(uint64_t, uint64_t, uint64_t);
bool ff_vive_vcd_single(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcd_terminate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vcd_unlink(uint64_t, uint64_t, uint64_t *);
#endif
