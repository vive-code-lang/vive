/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_GAME_BANKS_H
#define VIVE_GAME_BANKS_H
#include "vive_game_audio.h"

PsxProbe vive_fsb_probe, vive_redspark_probe;
PsxHeader vive_fsb_header;
PsxPacket vive_fsb_packet, vive_redspark_packet;
bool vive_redspark_header(uint64_t, uint8_t *, size_t);

bool ff_vive_bank_try_audio(uint64_t, uint64_t *);
bool ff_vive_bank_read16le(uint64_t, uint64_t *);
bool ff_vive_bank_unsupported(uint64_t, uint64_t, uint64_t);
bool ff_vive_bank_save(uint64_t, uint64_t);
bool ff_vive_bank_load(uint64_t, uint64_t *);
bool ff_vive_bank_read_slab(uint64_t, uint8_t *, size_t);
bool ff_vive_bank_invalid_rate(uint64_t, uint64_t);
bool ff_vive_bank_coefficients(uint64_t, uint64_t);
bool ff_vive_bank_copy_coefficients(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_bank_samples(uint64_t, uint64_t *);
bool ff_vive_bank_invalid_status(uint64_t *);
#endif
