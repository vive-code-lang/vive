/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIREQ_SETUP_API_H
#define VIVE_FIREQ_SETUP_API_H
#include <stdbool.h>
#include <stdint.h>

bool vive_fireq_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fireq_close(uint64_t);
#define FIREQ_TX_API(slot) \
    bool vfireq_open_##slot(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *); \
    bool vfireq_close_##slot(uint64_t)
FIREQ_TX_API(rdft);
FIREQ_TX_API(irdft);
FIREQ_TX_API(fft_ctx);
FIREQ_TX_API(cepstrum_rdft);
FIREQ_TX_API(cepstrum_irdft);
FIREQ_TX_API(analysis_irdft);
FIREQ_TX_API(analysis_rdft);
#undef FIREQ_TX_API
#define FIREQ_BUF_API(slot) \
    bool vfireq_alloc_##slot(uint64_t, uint64_t); \
    bool vfireq_free_##slot(uint64_t)
FIREQ_BUF_API(analysis_buf);
FIREQ_BUF_API(analysis_tbuf);
FIREQ_BUF_API(dump_buf);
FIREQ_BUF_API(kernel_tmp_buf);
FIREQ_BUF_API(kernel_tmp_tbuf);
FIREQ_BUF_API(kernel_buf);
FIREQ_BUF_API(tx_buf);
FIREQ_BUF_API(cepstrum_buf);
FIREQ_BUF_API(cepstrum_tbuf);
FIREQ_BUF_API(conv_buf);
FIREQ_BUF_API(conv_idx);
#undef FIREQ_BUF_API
bool vfireq_free_commands(uint64_t);
bool vfireq_bad_geometry(uint64_t, uint64_t);
bool vfireq_shape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vfireq_fixed(uint64_t, uint64_t);
bool vfireq_options(uint64_t, uint64_t *, uint64_t *);
bool vfireq_generate(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
