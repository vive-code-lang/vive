/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_aacr_fdsp(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacr_mdct(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacr_bins(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacr_elements(uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacr_plane(uint64_t, uint64_t, uint64_t);
bool ff_vive_aacr_drop_mdct(uint64_t, uint64_t);
bool ff_vive_aacr_drop_psy(uint64_t);
bool ff_vive_aacr_drop_lpc(uint64_t);
bool ff_vive_aacr_free(uint64_t, uint64_t);
bool ff_vive_aacr_close_queue(uint64_t);
bool vive_aacr_average(uint64_t, uint64_t, uint64_t *);
bool vive_aacr_dsp(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aacr_buffers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aacr_release(uint64_t);
