/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MJPEG_METADATA_H
#define VIVE_MJPEG_METADATA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jmeta_polarity(uint64_t job, uint64_t field);
bool ff_vive_jmeta_avid_note(uint64_t job, uint64_t size, uint64_t value);
bool ff_vive_jmeta_size(uint64_t job, uint64_t comment, uint64_t *status, uint64_t *size, uint64_t *invalid, uint64_t *nomem);
bool ff_vive_jmeta_cursor(uint64_t job, uint64_t at);
bool ff_vive_jmeta_flags(uint64_t job, uint64_t *strict, uint64_t *picture, uint64_t *codes, uint64_t *bayer, uint64_t *got, uint64_t *rgb, uint64_t *pegasus, uint64_t *tag);
bool ff_vive_jmeta_note(uint64_t job, uint64_t at, uint64_t kind, uint64_t a, uint64_t b, uint64_t c, uint64_t d);
bool ff_vive_jmeta_ratio(uint64_t job, uint64_t num, uint64_t den);
bool ff_vive_jmeta_adobe(uint64_t job, uint64_t transform);
bool ff_vive_jmeta_ljif(uint64_t job, uint64_t rgb, uint64_t pegasus);
bool ff_vive_jmeta_colr(uint64_t job, uint64_t value);
bool ff_vive_jmeta_xfrm(uint64_t job, uint64_t value);
bool ff_vive_jmeta_stereo_new(uint64_t job, uint64_t at, uint64_t *ok);
bool ff_vive_jmeta_stereo_type(uint64_t job, uint64_t layout, uint64_t inverse);
bool ff_vive_jmeta_exif_present(uint64_t job, uint64_t *present);
bool ff_vive_jmeta_exif(uint64_t job, uint64_t at, uint64_t length, uint64_t *parsed);
bool ff_vive_jmeta_icc_state(uint64_t job, uint64_t *count, uint64_t *read);
bool ff_vive_jmeta_icc_new(uint64_t job, uint64_t at, uint64_t count, uint64_t *ok);
bool ff_vive_jmeta_icc_count(uint64_t job, uint64_t count);
bool ff_vive_jmeta_icc_present(uint64_t job, uint64_t index, uint64_t *seen);
bool ff_vive_jmeta_icc_chunk(uint64_t job, uint64_t at, uint64_t length, uint64_t index, uint64_t *ok);
bool ff_vive_jmeta_icc_done(uint64_t job, uint64_t at, uint64_t read);
bool ff_vive_jmeta_comment(uint64_t job, uint64_t at, uint64_t length, uint64_t *ok);
bool ff_vive_jmeta_log_comment(uint64_t job);
bool ff_vive_jmeta_limited(uint64_t job);
bool ff_vive_jmeta_flip(uint64_t job);
bool ff_vive_jmeta_multiscope(uint64_t job);

bool vive_mjpeg_meta_avid(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_meta_app(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mjpeg_meta_comment(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mjpeg_meta_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
#endif
