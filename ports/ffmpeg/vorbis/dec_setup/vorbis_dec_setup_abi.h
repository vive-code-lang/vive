/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_VORBIS_DEC_SETUP_ABI_H
#define FF_VIVE_VORBIS_DEC_SETUP_ABI_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool ff_vds_active_counts(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vds_begin_open(uint64_t);
bool ff_vds_bitrates(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vds_book_format(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_book_storage(uint64_t, uint64_t, uint64_t *);
bool ff_vds_book_vectors(uint64_t, uint64_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_book_vlc(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_coupling_create(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_coupling_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_diagnostic(uint64_t, uint64_t);
bool ff_vds_drop_audio(uint64_t);
bool ff_vds_drop_codebook(uint64_t, uint64_t);
bool ff_vds_drop_codebooks(uint64_t);
bool ff_vds_drop_floor_one(uint64_t, uint64_t);
bool ff_vds_drop_floor_zero(uint64_t, uint64_t);
bool ff_vds_drop_floors(uint64_t);
bool ff_vds_drop_mapping(uint64_t, uint64_t);
bool ff_vds_drop_mappings(uint64_t);
bool ff_vds_drop_residue(uint64_t, uint64_t);
bool ff_vds_drop_residues_modes(uint64_t);
bool ff_vds_drop_transform(uint64_t, uint64_t);
bool ff_vds_float_dsp(uint64_t, uint64_t *);
bool ff_vds_floor_bank(uint64_t, uint64_t, uint64_t *);
bool ff_vds_floor_kind(uint64_t, uint64_t, uint64_t *);
bool ff_vds_floor_one(uint64_t, uint64_t, uint64_t *);
bool ff_vds_floor_type(uint64_t, uint64_t, uint64_t);
bool ff_vds_floor_zero(uint64_t, uint64_t, uint64_t *);
bool ff_vds_frame_buffers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_ident_base(uint64_t, uint64_t, uint64_t);
bool ff_vds_layout(uint64_t);
bool ff_vds_lsp_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_lsp_book(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_lsp_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_lsp_map(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_mode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_mux_channel(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_mux_create(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_new_mappings(uint64_t, uint64_t, uint64_t *);
bool ff_vds_new_modes(uint64_t, uint64_t, uint64_t *);
bool ff_vds_new_residues(uint64_t, uint64_t, uint64_t *);
bool ff_vds_open_header(uint64_t, uint64_t);
bool ff_vds_parse_codebooks(uint64_t, uint64_t *);
bool ff_vds_parse_floors(uint64_t, uint64_t *);
bool ff_vds_parse_mappings(uint64_t, uint64_t *);
bool ff_vds_parse_modes(uint64_t, uint64_t *);
bool ff_vds_parse_residues(uint64_t, uint64_t *);
bool ff_vds_parse_time(uint64_t, uint64_t *);
bool ff_vds_post_list(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_post_values(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_previous(uint64_t, uint64_t);
bool ff_vds_reset_packet(uint64_t);
bool ff_vds_residue(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_residue_book(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_residue_classes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_residue_pass(uint64_t, uint64_t, uint64_t);
bool ff_vds_samplerate(uint64_t, uint64_t);
bool ff_vds_split_headers(uint64_t, uint64_t *);
bool ff_vds_submap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_submap_count(uint64_t, uint64_t, uint64_t);
bool ff_vds_transform(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vds_window(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vds_zero_saved(uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vds_books(uint64_t x0, uint64_t x1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result);
bool vive_vds_expand_vectors(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t *result);
bool vive_vds_floor_map(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_vds_floor_one(uint64_t x0, uint64_t x1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint8_t *p6, size_t n6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result);
bool vive_vds_floor_posts(uint64_t x0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
bool vive_vds_floor_zero(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_vds_floors(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_vds_flush(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3);
bool vive_vds_free(uint64_t x0);
bool vive_vds_ident(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_vds_mappings(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vive_vds_modes(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_vds_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_vds_residues(uint64_t x0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_vds_setup(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_vds_time_domains(uint64_t x0, uint64_t x1, uint64_t *result);
#endif
#endif
