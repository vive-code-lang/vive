/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SPHERE_FIELDS_H
#define VIVE_FFMPEG_SPHERE_FIELDS_H
#include "libavutil/spherical.h"
#include <vive_sphere_formats.h>

static inline void ff_vive_sphere_fields(AVSphericalMapping *m, uint64_t projection,
                                         uint64_t yaw, uint64_t pitch, uint64_t roll, uint64_t padding,
                                         uint64_t left, uint64_t top, uint64_t right, uint64_t bottom)
{
    m->projection = projection;
    m->yaw = yaw; m->pitch = pitch; m->roll = roll;
    m->padding = padding;
    m->bound_left = left; m->bound_top = top;
    m->bound_right = right; m->bound_bottom = bottom;
}
#endif
