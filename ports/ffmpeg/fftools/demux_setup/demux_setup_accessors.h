/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DEMUX_SETUP_ACCESSORS_H
#define VIVE_FFMPEG_DEMUX_SETUP_ACCESSORS_H

/* Native call frames hold typed FFmpeg objects, including pointer-to-pointer
 * library arguments. Surface performs the branching between these operations. */
#define VIVE_DEMUX_READ(name, frame_type, expression)                   \
    bool name(uint64_t state, uint64_t *value)                       \
    {                                                                 \
        frame_type *s = (frame_type *)(uintptr_t)state;              \
        *value = (expression);                                        \
        return true;                                                  \
    }

#define VIVE_DEMUX_APPLY(name, frame_type, expression)                  \
    bool name(uint64_t state)                                         \
    {                                                                 \
        frame_type *s = (frame_type *)(uintptr_t)state;              \
        expression;                                                   \
        return true;                                                  \
    }

#endif
