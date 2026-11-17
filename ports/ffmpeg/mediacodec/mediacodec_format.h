/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MEDIACODEC_FORMAT_H
#define VIVE_MEDIACODEC_FORMAT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_media_codec_profile(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_media_codec_dimensions(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_media_codec_decoder_fields(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_media_codec_rate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_media_codec_quantizers(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t);
bool vive_media_codec_timing(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_media_codec_config_slice(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_media_codec_packet_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_media_codec_packet_copy(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_media_codec_output_event(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mediacodec_set_int(uint64_t, uint64_t, uint64_t);
#endif
