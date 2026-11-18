/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_aace_window_mul(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aace_window_copy(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aace_window_zero(uint64_t, uint64_t, uint64_t);
bool ff_vive_aace_transform(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aace_commit_overlap(uint64_t);
bool ff_vive_aace_shift_plane(uint64_t, uint64_t);
bool ff_vive_aace_input_copy(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aace_input_zero(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aace_window(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aace_copy_input(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
bool vive_aace_clipping(const uint8_t *, size_t, uint64_t, uint64_t, uint8_t *, size_t,
                        uint8_t *, size_t, uint64_t *);
bool vive_aace_spectral_range(const uint8_t *, size_t, uint64_t);
bool vive_aace_attenuate(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
