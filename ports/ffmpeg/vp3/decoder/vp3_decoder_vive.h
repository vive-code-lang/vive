/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP3_DECODER_H
#define VIVE_VP3_DECODER_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool ff_vp3_frame_message(uint64_t id, uint64_t reason);
bool ff_vp3_end_decoder(uint64_t id);
bool ff_vp3_config_packet(uint64_t id, uint64_t setup, uint64_t position, uint64_t *status);
bool ff_vp3_restart(uint64_t id, uint64_t *status);
bool ff_vp3_key_flag(uint64_t id, uint64_t key);
bool ff_vp3_controls(uint64_t id, uint64_t *version, uint64_t *frags, uint64_t *threads,
                     uint64_t *skip_frame, uint64_t *skip_filter, uint64_t *vp4);
bool ff_vp3_quantizers(uint64_t id, uint64_t count, uint64_t skip);
bool ff_vp3_rebuild_filter(uint64_t id);
bool ff_vp3_rebuild_quant(uint64_t id, uint64_t index);
bool ff_vp3_borrow_frame(uint64_t id, uint64_t golden, uint64_t *status);
bool ff_vp3_begin_picture(uint64_t id, uint64_t key, uint64_t *scratch, uint64_t *pitch);
bool ff_vp3_workspace(uint64_t id, uint64_t size, uint64_t *ok);
bool ff_vp3_set_version(uint64_t id, uint64_t version);
bool ff_vp3_mb_size(uint64_t id, uint64_t *w, uint64_t *h);
bool ff_vp3_set_golden(uint64_t id);
bool ff_vp3_has_golden(uint64_t id, uint64_t *present);
bool ff_vp3_seed_reference(uint64_t id);
bool ff_vp3_prepare_data(uint64_t id, uint64_t position);
bool ff_vp3_unpack(uint64_t id, uint64_t stage, uint64_t *status);
bool ff_vp3_damage(uint64_t id);
bool ff_vp3_display_shape(uint64_t id, uint64_t *h, uint64_t *cy, uint64_t *flip, uint64_t *slices);
bool ff_vp3_display_stride(uint64_t id, uint64_t plane, uint64_t *pitch);
bool ff_vp3_display_offset(uint64_t id, uint64_t plane, uint64_t offset);
bool ff_vp3_start_slices(uint64_t id);
bool ff_vp3_render_slice(uint64_t id, uint64_t index);
bool ff_vp3_filter_row(uint64_t id, uint64_t plane, uint64_t row);
bool ff_vp3_finish_picture(uint64_t id, uint64_t height);
bool ff_vp3_crop_sizes(uint64_t id, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h,
                       uint64_t *coded_w, uint64_t *coded_h);
bool ff_vp3_publish(uint64_t id, uint64_t left, uint64_t right, uint64_t top, uint64_t bottom, uint64_t *status);
bool ff_vp3_open_version(uint64_t id, uint64_t version);
bool ff_vp3_missing_vp4(uint64_t id);
bool ff_vp3_open_image(uint64_t id, uint64_t width, uint64_t height);
bool ff_vp3_open_dsp(uint64_t id, uint64_t is_theora);
bool ff_vp3_chroma(uint64_t id, uint64_t *x, uint64_t *y, uint64_t *status);
bool ff_vp3_grid(uint64_t id, uint64_t grid, uint64_t yw, uint64_t yh, uint64_t cw, uint64_t ch,
                 uint64_t luma, uint64_t chroma, uint64_t total, uint64_t v_start);
bool ff_vp3_open_defaults(uint64_t id, uint64_t vp4);
bool ff_vp3_vlcs_shared(uint64_t id, uint64_t *copy);
bool ff_vp3_vlcs_new(uint64_t id, uint64_t *ok);
bool ff_vp3_init_vlc(uint64_t id, uint64_t table, uint64_t theora, uint64_t vp4, uint64_t *status);
bool ff_vp3_static_table(uint64_t object, uint64_t table, uint64_t axis, uint64_t index);
bool ff_vp3_static_tables(uint64_t id);
bool ff_vp3_map_blocks(uint64_t id);
bool ff_vp3_free_array(uint64_t id, uint64_t index);
bool ff_vp3_alloc_array(uint64_t id, uint64_t index, uint64_t count, uint64_t clear, uint64_t *ok);
bool ff_vp3_invalidate_counts(uint64_t id);
bool ff_vp3_drop_frame(uint64_t id, uint64_t slot);
bool ff_vp3_close_tables(uint64_t id);
bool ff_vp3_release_vlcs(uint64_t id);
bool ff_vp3_free_vlc(uint64_t object, uint64_t index);
bool ff_vp3_share_frame(uint64_t dst, uint64_t src, uint64_t slot);
bool ff_vp3_thread_quant(uint64_t dst, uint64_t src, uint64_t slot);
bool ff_vp3_thread_bounds(uint64_t dst, uint64_t src);
bool ff_vp3_thread_params(uint64_t dst, uint64_t src);
bool ff_vp3_invalid_run(uint64_t context, uint64_t full);
bool ff_vp3_start_list(uint64_t context, uint64_t key);
bool ff_vp3_finish_plane(uint64_t context, uint64_t plane, uint64_t count, uint64_t total);
bool ff_vp4_bad_mb_run(uint64_t context);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp3_fragment_map(uint8_t *map, size_t map_bytes, uint64_t ysw, uint64_t ysh, uint64_t csw,
                           uint64_t csh, uint64_t yw, uint64_t yh, uint64_t cw, uint64_t ch, uint64_t u_start,
                           uint64_t v_start, uint64_t big);
bool vive_vp3_dequantizer(uint64_t slot, uint64_t q, uint64_t version, uint64_t big, const uint8_t *ac,
                          size_t ac_bytes, const uint8_t *dc, size_t dc_bytes, const uint8_t *counts,
                          size_t counts_bytes, const uint8_t *sizes, size_t sizes_bytes, const uint8_t *bases,
                          size_t bases_bytes, const uint8_t *matrices, size_t matrices_bytes,
                          const uint8_t *permutation, size_t permutation_bytes, uint8_t *output,
                          size_t output_bytes);
bool vive_vp3_qindices(const uint8_t *data, size_t data_bytes, uint64_t origin, uint64_t limit, uint64_t nquant,
                       uint64_t coded, const uint8_t *order, size_t order_bytes, uint8_t *frags,
                       size_t frags_bytes, uint64_t stride, uint64_t field, uint64_t big, const uint8_t *table,
                       size_t table_bytes, uint64_t *out_status, uint64_t *out_next_position);
bool vive_vp3_superblocks(uint64_t ctx, const uint8_t *data, size_t data_bytes, uint64_t origin, uint64_t limit,
                          uint64_t key, uint64_t theora, uint64_t y_count, uint64_t c_count, uint64_t big,
                          const uint8_t *super_vlc, size_t super_vlc_bytes, const uint8_t *frag_vlc,
                          size_t frag_vlc_bytes, uint8_t *flags, size_t flags_bytes, const uint8_t *map,
                          size_t map_bytes, uint8_t *frags, size_t frags_bytes, uint8_t *macroblocks,
                          size_t macroblocks_bytes, uint8_t *listed, size_t listed_bytes, uint8_t *cached,
                          size_t cached_bytes, uint8_t *coefficients, size_t coefficients_bytes, uint64_t stride,
                          uint64_t mode_at, uint64_t invalid, uint64_t *out_status, uint64_t *out_next_position);
bool vive_vp3_modes(const uint8_t *data, size_t data_bytes, uint64_t origin, uint64_t limit, uint64_t key,
                    uint64_t sw, uint64_t sh, uint64_t mw, uint64_t mh, uint64_t yw, uint64_t cw, uint64_t u,
                    uint64_t v, uint64_t xs, uint64_t ys, uint64_t big, const uint8_t *alphabet,
                    size_t alphabet_bytes, const uint8_t *vlc, size_t vlc_bytes, uint8_t *macroblocks,
                    size_t macroblocks_bytes, uint8_t *frags, size_t frags_bytes, uint64_t stride, uint64_t at,
                    uint64_t *out_status, uint64_t *out_next_position);
bool vive_vp4_macroblocks(uint64_t ctx, const uint8_t *data, size_t data_bytes, uint64_t origin, uint64_t limit,
                          uint64_t key, uint64_t ysw, uint64_t ysh, uint64_t csw, uint64_t csh, uint64_t mw,
                          uint64_t mh, uint64_t cmw, uint64_t cmh, uint64_t yw, uint64_t yh, uint64_t cw,
                          uint64_t ch, uint64_t u, uint64_t v, uint64_t total, uint64_t big, uint64_t invalid,
                          uint8_t *macroblocks, size_t macroblocks_bytes, uint8_t *coding, size_t coding_bytes,
                          uint8_t *frags, size_t frags_bytes, uint64_t stride, uint64_t mode_at,
                          const uint8_t *vlc0, size_t vlc0_bytes, const uint8_t *vlc1, size_t vlc1_bytes,
                          const uint8_t *selectors, size_t selectors_bytes, uint64_t *out_status,
                          uint64_t *out_next_position);
bool vive_vp3_vectors(const uint8_t *data, size_t data_bytes, uint64_t origin, uint64_t limit, uint64_t key,
                      uint64_t version, uint64_t sw, uint64_t sh, uint64_t mw, uint64_t mh, uint64_t yw,
                      uint64_t cw, uint64_t xs, uint64_t ys, uint64_t big, const uint8_t *fixed,
                      size_t fixed_bytes, const uint8_t *vp3_vlc, size_t vp3_vlc_bytes, const uint8_t *vp4_vlc,
                      size_t vp4_vlc_bytes, const uint8_t *rows, size_t rows_bytes, const uint8_t *selector,
                      size_t selector_bytes, const uint8_t *modes, size_t modes_bytes, const uint8_t *frags,
                      size_t frags_bytes, uint64_t stride, uint64_t at, uint8_t *luma, size_t luma_bytes,
                      uint8_t *chroma, size_t chroma_bytes, uint64_t *out_status, uint64_t *out_next_position);
bool vive_vp3_frame(uint64_t job, const uint8_t *data, size_t data_bytes, uint64_t size, uint64_t theora,
                    uint64_t big, uint8_t *qps, size_t qps_bytes, const uint8_t *filters, size_t filters_bytes,
                    uint64_t unsupported, uint64_t missing, uint64_t nomem, uint64_t *out_status);
bool vive_vp3_decoder_init(uint64_t ctx, uint64_t tag, uint64_t coded_w, uint64_t coded_h, uint64_t is_theora,
                           uint64_t got_tables, uint64_t vp4, uint64_t big, const uint8_t *zig, size_t zig_bytes,
                           uint8_t *scan, size_t scan_bytes, uint8_t *permutation, size_t permutation_bytes,
                           uint8_t *qps, size_t qps_bytes, uint64_t missing, uint64_t unsupported,
                           uint64_t nomem, uint64_t *out_status);
bool vive_vp3_codec_defaults(const uint8_t *ydc, size_t ydc_bytes, const uint8_t *cdc, size_t cdc_bytes,
                             const uint8_t *ac, size_t ac_bytes, const uint8_t *luma, size_t luma_bytes,
                             const uint8_t *chroma, size_t chroma_bytes, const uint8_t *inter,
                             size_t inter_bytes, const uint8_t *limits, size_t limits_bytes, uint8_t *dc_out,
                             size_t dc_out_bytes, uint8_t *ac_out, size_t ac_out_bytes, uint8_t *base,
                             size_t base_bytes, uint8_t *filter, size_t filter_bytes, uint8_t *ranges,
                             size_t ranges_bytes, uint8_t *sizes, size_t sizes_bytes, uint8_t *bases,
                             size_t bases_bytes, uint64_t big);
bool vive_vp3_static_codebooks(uint64_t job, uint64_t vp4);
bool vive_vp3_free_codebooks(uint64_t object, uint64_t count);
bool vive_vp3_flush(uint64_t ctx);
bool vive_vp3_end(uint64_t ctx);
bool vive_vp3_sync(uint64_t dst, uint64_t src, uint64_t same, uint64_t big, const uint8_t *old, size_t old_bytes,
                   const uint8_t *incoming, size_t incoming_bytes);
#endif
#endif
