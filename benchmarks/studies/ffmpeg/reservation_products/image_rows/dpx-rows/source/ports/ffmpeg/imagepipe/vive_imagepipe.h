/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IMAGEPIPE_H
#define VIVE_IMAGEPIPE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_imagepipe_clock(uint64_t mode, uint64_t nanoseconds, uint64_t rate_num, uint64_t rate_den,
                          uint64_t *num, uint64_t *den, uint64_t *publish_rate);
bool vive_imagepipe_stream(uint64_t video, uint64_t audio, uint64_t registered, uint64_t pixel,
                           uint64_t width, uint64_t height, uint64_t *codec, uint64_t *is_video,
                           uint64_t *format, uint64_t *w, uint64_t *h);
bool vive_imagepipe_initial(uint64_t *count, uint64_t *number, uint64_t *pipe, uint64_t *parsing);
bool vive_imagepipe_read(uint64_t job, uint64_t eof_set, uint64_t loop, uint64_t frame, uint64_t parser,
                         uint64_t count, uint64_t number, uint64_t pts, uint64_t invalid, uint64_t range,
                         uint64_t *status);
bool ff_vive_img_eof(uint64_t job, uint64_t *eof);
bool ff_vive_img_seek(uint64_t job, uint64_t *pos);
bool ff_vive_img_extent(uint64_t job, uint64_t *size);
bool ff_vive_img_alloc(uint64_t job, uint64_t size, uint64_t *code, uint64_t *pos);
bool ff_vive_img_read(uint64_t job, uint64_t size, uint64_t *count);
bool ff_vive_img_publish(uint64_t job, uint64_t size, uint64_t pos, uint64_t stream, uint64_t flags,
                         uint64_t count, uint64_t number, uint64_t pts);
bool ff_vive_img_dispose(uint64_t job);
bool vive_imagepipe_gray(const uint8_t *src, size_t length, const uint8_t *name, size_t name_len,
                         uint64_t yuv, uint64_t *score);
typedef bool ViveImagePipeProbe(const uint8_t *data, size_t length, uint64_t logical, uint64_t *score);
#define VIVE_IMAGEPIPE_SIGNATURES(F) \
    F(cri) F(dds) F(dpx) F(exr) F(gem) \
    F(gif) F(hdr) F(j2k) F(jpegxs) F(pcx) \
    F(pgx) F(photocd) F(pictor) F(psd) F(qdraw) \
    F(qoi) F(sgi) F(sunrast) F(svg) F(tiff) \
    F(vbn) F(webp) F(xbm) F(xpm) F(xwd)
#define VIVE_IMAGEPIPE_DECLARE(name) ViveImagePipeProbe vive_imagepipe_##name;
VIVE_IMAGEPIPE_SIGNATURES(VIVE_IMAGEPIPE_DECLARE)
#undef VIVE_IMAGEPIPE_DECLARE
ViveImagePipeProbe vive_imagepipe_jpegxl;
bool vive_imagepipe_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_imagepipe_finish(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_imagepipe_png(const uint8_t *, size_t, uint64_t *);
bool vive_imagepipe_bmp(const uint8_t *, size_t, uint64_t *);
bool vive_imagepipe_pnm(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_imagepipe_jpeg(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_imagepipe_jpegls(const uint8_t *, size_t, uint64_t *);
#endif
