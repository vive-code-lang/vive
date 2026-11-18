/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_SPECTRUM_H
#define VIVE_AAC_SPECTRUM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool ViveAACSpectrum(const uint8_t *,size_t,uint64_t,uint64_t,const uint8_t *,size_t,
    const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
    uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
extern ViveAACSpectrum vive_aac_spectral_float,vive_aac_spectral_fixed;
bool vive_aac_spectral_dequant_fixed(uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
typedef bool ViveAACSpectrumBlock(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t *);
extern ViveAACSpectrumBlock vive_aac_spectrum_block_float, vive_aac_spectrum_block_fixed;
bool vive_aac_cce_block_float(uint64_t, uint64_t *);
bool vive_aac_cce_block_fixed(uint64_t, uint64_t *);
bool ff_vive_aac_block_float_scale(uint64_t, uint8_t *, size_t, uint64_t);
extern unsigned ff_vive_aac_spectral_table_bytes[11];
size_t ff_vive_aac_spectral_vector_bytes(unsigned book);
#endif
