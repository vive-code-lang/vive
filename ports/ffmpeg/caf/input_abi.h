/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CAF_INPUT_ABI_H
#define VIVE_FFMPEG_CAF_INPUT_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_caf_demux_probe(const uint8_t *, size_t, uint64_t *);
bool vive_caf_demux_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_caf_metadata_alac_prefix(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_caf_metadata_opus_extra(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_cafd_uint(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cafd_tell(uint64_t, uint64_t *);
bool ff_vive_cafd_eof(uint64_t, uint64_t *);
bool ff_vive_cafd_seekable(uint64_t, uint64_t *);
bool ff_vive_cafd_skip(uint64_t, uint64_t);
bool ff_vive_cafd_seek(uint64_t, uint64_t);
bool ff_vive_cafd_error(uint64_t, uint64_t *);
bool ff_vive_cafd_log(uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_cafm_stream(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cafm_ids(uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cafm_esds(uint64_t);
bool ff_vive_cafm_preamble(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cafm_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cafm_release(uint64_t);
bool ff_vive_cafm_read_extra(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cafm_extra(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cafm_word(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cafm_alac(uint64_t);
bool ff_vive_cafm_opus(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cafm_string(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cafm_store(uint64_t);

bool ff_vive_cafd_new(uint64_t, uint64_t *);
bool ff_vive_cafd_rate(uint64_t, uint64_t);
bool ff_vive_cafd_tag(uint64_t, uint64_t);
bool ff_vive_cafd_block(uint64_t, uint64_t);
bool ff_vive_cafd_frames(uint64_t, uint64_t, uint64_t);
bool ff_vive_cafd_channels(uint64_t, uint64_t);
bool ff_vive_cafd_bits(uint64_t, uint64_t);
bool ff_vive_cafd_bitrate(uint64_t, uint64_t);
bool ff_vive_cafd_pcm(uint64_t, uint64_t, uint64_t);
bool ff_vive_cafd_codec(uint64_t, uint64_t);
bool ff_vive_cafd_first(uint64_t);
bool ff_vive_cafd_data(uint64_t, uint64_t, uint64_t);
bool ff_vive_cafd_window(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cafd_chan(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cafd_pakt(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cafd_summary(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cafd_count(uint64_t, uint64_t);
bool ff_vive_cafd_time_base(uint64_t, uint64_t);
bool ff_vive_cafd_intra(uint64_t, uint64_t *);
bool ff_vive_cafd_parse_headers(uint64_t);

#endif
