/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_OUTPUT_H
#define VIVE_FFMPEG_AVC_OUTPUT_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_frame_display(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
    uint64_t *, uint64_t *);
bool vive_avc_frame_properties(uint64_t, uint64_t *);
bool vive_avc_frame_select(uint64_t, uint64_t *);
#endif
bool vvafo_begin(uint64_t, uint64_t *, uint64_t *);
bool vvafo_process_timing(uint64_t, uint64_t *);
bool vvafo_timing_error(uint64_t);
bool vvafo_discard_timing(uint64_t);
bool vvafo_presentation(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t
    *, uint64_t *, uint64_t *);
bool vvafo_fields(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvafo_common_sei(uint64_t, uint64_t, uint64_t *);
bool vvafo_timecodes(uint64_t, uint64_t *);
bool vvafo_new_timecodes(uint64_t, uint64_t *, uint64_t *);
bool vvafo_timecode_count(uint64_t, uint64_t);
bool vvafo_timecode_item(uint64_t, uint64_t, uint64_t);
bool vvafo_consume_timecodes(uint64_t);
bool vvafo_stream(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
    uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvafo_reset(uint64_t, uint64_t, uint64_t);
bool vvafo_picture_reset(uint64_t, uint64_t);
bool vvafo_history(uint64_t, uint64_t, uint64_t *);
bool vvafo_put_history(uint64_t, uint64_t, uint64_t);
bool vvafo_set_reorder(uint64_t, uint64_t);
bool vvafo_note(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvafo_delayed(uint64_t, uint64_t, uint64_t *);
bool vvafo_put_delayed(uint64_t, uint64_t, uint64_t);
bool vvafo_picture(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvafo_delay_ref(uint64_t, uint64_t);
bool vvafo_next_poc(uint64_t, uint64_t);
bool vvafo_show(uint64_t, uint64_t);
bool vvafo_recovery(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvafo_corrupt(uint64_t);
#endif
