/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RIFF_WAV_DEMUX_H
#define VIVE_RIFF_WAV_DEMUX_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_wav_demux_probe(const uint8_t *data, size_t bytes, uint64_t strength, uint64_t *score);
bool vive_wav_demux_next(uint64_t io, uint64_t big, uint64_t *tag, uint64_t *size);
bool vive_wav_demux_align(uint64_t offset, uint64_t origin, uint64_t *aligned);
bool vive_wav_demux_format(uint64_t ctx, uint64_t io, uint64_t stream, uint64_t size, uint64_t rifx, uint64_t *status);
bool vive_wav_demux_xma2(uint64_t ctx, uint64_t io, uint64_t stream, uint64_t size, uint64_t invalid, uint64_t *status);
bool vive_wav_demux_bext(uint64_t ctx, uint64_t size, uint64_t nomem, uint8_t *work, size_t capacity, uint64_t *status);
bool vive_wav_demux_header(uint64_t ctx, uint64_t io, uint64_t wav, uint64_t invalid, uint64_t nomem, uint8_t *label, size_t capacity, uint64_t *status);

bool ff_vive_wd_begin(uint64_t, uint64_t);
bool ff_vive_wd_bext(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_bext_alloc(uint64_t, uint64_t *);
bool ff_vive_wd_bext_free(uint64_t);
bool ff_vive_wd_bext_history_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_bext_history_set(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_bext_read(uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_wd_bext_set(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_wd_big(uint64_t);
bool ff_vive_wd_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_block(uint64_t, uint64_t);
bool ff_vive_wd_channels(uint64_t, uint64_t);
bool ff_vive_wd_chapter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_chapter_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_chapters(uint64_t, uint64_t *);
bool ff_vive_wd_clock(uint64_t, uint64_t, uint64_t);
bool ff_vive_wd_codec_ids(uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wd_context_io(uint64_t, uint64_t *);
bool ff_vive_wd_data_end(uint64_t, uint64_t *);
bool ff_vive_wd_end(uint64_t, uint64_t);
bool ff_vive_wd_endian(uint64_t, uint64_t *);
bool ff_vive_wd_eof(uint64_t, uint64_t *);
bool ff_vive_wd_extra(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wd_float16(uint64_t);
bool ff_vive_wd_float24(uint64_t);
bool ff_vive_wd_format(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wd_get_extra(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_id3_apic(uint64_t, uint64_t);
bool ff_vive_wd_id3_chapters(uint64_t, uint64_t);
bool ff_vive_wd_id3_free(uint64_t);
bool ff_vive_wd_id3_priv(uint64_t, uint64_t);
bool ff_vive_wd_id3_read(uint64_t, uint64_t *);
bool ff_vive_wd_info(uint64_t, uint64_t);
bool ff_vive_wd_label_read(uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_wd_label_set(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_wd_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wd_max_size(uint64_t, uint64_t);
bool ff_vive_wd_metadata(uint64_t, uint64_t);
bool ff_vive_wd_move_chunk(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_new(uint64_t, uint64_t *);
bool ff_vive_wd_rate(uint64_t, uint64_t *);
bool ff_vive_wd_raw(uint64_t);
bool ff_vive_wd_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_seekable(uint64_t, uint64_t *);
bool ff_vive_wd_set_duration(uint64_t, uint64_t);
bool ff_vive_wd_set_rate(uint64_t, uint64_t);
bool ff_vive_wd_size(uint64_t, uint64_t *);
bool ff_vive_wd_spdif(uint64_t, uint64_t);
bool ff_vive_wd_stream_probe(uint64_t);
bool ff_vive_wd_tag(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wd_tell(uint64_t, uint64_t *);
bool ff_vive_wd_uint(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_video_block(uint64_t, uint64_t);
bool ff_vive_wd_video_config(uint64_t, uint64_t);
bool ff_vive_wd_video_extra(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_video_frames(uint64_t, uint64_t);
bool ff_vive_wd_video_height(uint64_t, uint64_t);
bool ff_vive_wd_video_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_video_offset(uint64_t, uint64_t);
bool ff_vive_wd_video_type(uint64_t);
bool ff_vive_wd_video_width(uint64_t, uint64_t);
bool ff_vive_wd_waveformat(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wd_xma(uint64_t);
bool ff_vive_wd_xma2(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
