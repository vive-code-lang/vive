/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_WEBP_STREAM_H
#define VIVE_WEBP_STREAM_H
#include "../media.h"
#include "../swscale/image_buffer.h"

bool vive_webp_packet_size(const uint8_t *,size_t,uint64_t *);
bool webp_stream_decode(const struct Input *in,const char *dest,bool overwrite,const char *raw,
                        uint64_t limit,struct ViveImageTarget target);
#endif
