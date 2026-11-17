/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FBDEV_SESSION_H
#define VIVE_FBDEV_SESSION_H
#include <vive_fbdev.h>
#include "libavformat/avformat.h"

typedef struct {
    AVFormatContext *s;
    struct fb_var_screeninfo *var;
    struct fb_fix_screeninfo *fix;
    int *fd;
    uint8_t **mapped;
    int output;
} FFViveFrameBuffer;

#define VIVE_FB_SESSION(s, state, output) \
    (FFViveFrameBuffer){s, &(state)->varinfo, &(state)->fixinfo, &(state)->fd, &(state)->data, output}

int ff_vive_fb_prepare(FFViveFrameBuffer *device, uint64_t *format);
void ff_vive_fb_release(FFViveFrameBuffer *device);
void ff_vive_fb_refresh(FFViveFrameBuffer *device);
#endif
