/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MEDIA_IO_H
#define VIVE_FFMPEG_MEDIA_IO_H

#include <stdbool.h>
#include <libavformat/avformat.h>

struct ViveImageInputs {
    int first;
    int64_t count;
    bool split_planes;
};

int vive_image_inputs(AVFormatContext *ctx, struct ViveImageInputs *images);
bool vive_media_stdout(const char *url);
int vive_open_media_output(const char *input, const char *output, bool overwrite,
                           const struct ViveImageInputs *images);

#endif
