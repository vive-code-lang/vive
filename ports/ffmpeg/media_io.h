/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MEDIA_IO_H
#define VIVE_FFMPEG_MEDIA_IO_H

#include <stdbool.h>
#include <sys/types.h>
#include <libavformat/avformat.h>

struct ViveImageInputs {
    int first;
    int64_t count;
    bool image2;
    bool split_planes;
};

struct ViveFileIdentity { dev_t device; ino_t inode; };

struct ViveMediaInput {
    AVFormatContext *active;
    struct ViveImageInputs images;
    struct ViveFileIdentity *opened;
    unsigned count, capacity;
    bool input_claimed;
    bool output_open;
    struct ViveFileIdentity output;
    AVIOContext *replay, *replay_source;
    int prefix;
};

int vive_open_media_input(AVFormatContext **ctx, struct ViveMediaInput *input,
                          const char *url, const AVInputFormat *format);
void vive_close_media_input(AVFormatContext **ctx);
bool vive_media_stdout(const char *url);
int vive_open_media_output(const char *input, const char *output, bool overwrite,
                           struct ViveMediaInput *source);

#endif
