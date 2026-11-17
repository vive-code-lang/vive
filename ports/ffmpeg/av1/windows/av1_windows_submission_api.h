/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_WINDOWS_SUBMISSION_API_H
#define VIVE_AV1_WINDOWS_SUBMISSION_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_av1_windows_start(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_windows_slice(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_windows_payload(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_av1_windows_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_windows_finish(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_windows_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_windows_close(uint64_t, uint64_t, uint64_t *);

/* A job borrows real SDK/decoder objects for one callback. Data pointers are
 * views into that callback's picture, packet and mapping. */
typedef enum AV1WindowsOp {
    AV1_WIN_FILL, AV1_WIN_RESERVE, AV1_WIN_MAP, AV1_WIN_UNMAP, AV1_WIN_PUBLISH,
    AV1_WIN_FINISH, AV1_WIN_INIT, AV1_WIN_CACHED, AV1_WIN_ALLOCATE, AV1_WIN_FREE,
    AV1_WIN_CLOSE, AV1_WIN_SHORT
} AV1WindowsOp;

typedef struct AV1WindowsJob {
    void *driver;
    int (*invoke)(struct AV1WindowsJob *, AV1WindowsOp, unsigned, unsigned);
    uint8_t **stream;
    unsigned *length, *tiles;
    const uint8_t *source;
    uint8_t *mapped;
    size_t source_size, capacity;
} AV1WindowsJob;

#define AV1_WIN_LEAF0(name, op) \
    static inline bool ff_vive_av1_win_##name(uint64_t handle, uint64_t *status) \
    { AV1WindowsJob *j = (void *)(uintptr_t)handle; *status = (uint32_t)j->invoke(j, op, 0, 0); return true; }
#define AV1_WIN_LEAF1(name, op) \
    static inline bool ff_vive_av1_win_##name(uint64_t handle, uint64_t a, uint64_t *status) \
    { AV1WindowsJob *j = (void *)(uintptr_t)handle; *status = (uint32_t)j->invoke(j, op, a, 0); return true; }
AV1_WIN_LEAF0(fill, AV1_WIN_FILL)
AV1_WIN_LEAF0(map, AV1_WIN_MAP)
AV1_WIN_LEAF0(unmap, AV1_WIN_UNMAP)
AV1_WIN_LEAF0(finish, AV1_WIN_FINISH)
AV1_WIN_LEAF0(cached, AV1_WIN_CACHED)
AV1_WIN_LEAF0(allocate, AV1_WIN_ALLOCATE)
AV1_WIN_LEAF0(close, AV1_WIN_CLOSE)
AV1_WIN_LEAF1(publish, AV1_WIN_PUBLISH)
AV1_WIN_LEAF1(init, AV1_WIN_INIT)
#undef AV1_WIN_LEAF0
#undef AV1_WIN_LEAF1

static inline bool ff_vive_av1_win_reserve(uint64_t handle, uint64_t total, uint64_t old, uint64_t *status)
{
    AV1WindowsJob *j = (void *)(uintptr_t)handle;
    *status = (uint32_t)j->invoke(j, AV1_WIN_RESERVE, total, old);
    return true;
}
static inline bool ff_vive_av1_win_copy(uint64_t handle, uint64_t padded, uint64_t *size, uint64_t *fits)
{
    AV1WindowsJob *j = (void *)(uintptr_t)handle;
    if (!j->mapped) { *size = *fits = 0; return true; }
    return vive_av1_windows_payload(j->source, j->source_size, j->mapped, j->capacity, padded, size, fits);
}
static inline bool ff_vive_av1_win_reset(uint64_t handle, uint64_t modern)
{
    AV1WindowsJob *j = (void *)(uintptr_t)handle;
    *j->stream = NULL;
    *j->length = 0;
    if (modern) *j->tiles = 0;
    return true;
}
static inline bool ff_vive_av1_win_borrow(uint64_t handle)
{
    AV1WindowsJob *j = (void *)(uintptr_t)handle;
    *j->stream = (uint8_t *)j->source;
    return true;
}
static inline bool ff_vive_av1_win_count(uint64_t handle, uint64_t n)
{
    *((AV1WindowsJob *)(uintptr_t)handle)->tiles = n;
    return true;
}
static inline bool ff_vive_av1_win_length(uint64_t handle, uint64_t n)
{
    *((AV1WindowsJob *)(uintptr_t)handle)->length = n;
    return true;
}
static inline bool ff_vive_av1_win_free(uint64_t handle)
{
    AV1WindowsJob *j = (void *)(uintptr_t)handle;
    j->invoke(j, AV1_WIN_FREE, 0, 0);
    return true;
}
/* FFmpeg supplies its native error values and reports short mappings through
 * the appropriate decoder log. */
bool ff_vive_av1_win_error(uint64_t handle, uint64_t reason, uint64_t *status);
/* These adapters expand in the FFmpeg translation units that own the SDK
 * types. The checked roots return a separate acceptance flag and codec status. */
#define AV1_WIN_RETURN(root, ...) do { \
    uint64_t result_; \
    av_assert0(vive_av1_windows_##root(__VA_ARGS__, &result_)); \
    return (int32_t)(uint32_t)result_; \
} while (0)

#define AV1_WIN_PICTURE(p) \
    .stream = (p) ? &(p)->bitstream : NULL, .length = (p) ? &(p)->bitstream_size : NULL, \
    .tiles = (p) ? &(p)->tile_count : NULL
#define AV1_WIN_SLICE(j, h, p, packet, size) do { \
    (j)->source = (packet); (j)->source_size = (size); \
    AV1_WIN_RETURN(slice, (uintptr_t)(j), (const uint8_t *)(h)->tile_group_info, \
        (size_t)(h)->tile_num * sizeof(*(h)->tile_group_info), (uint8_t *)(p)->tiles, sizeof((p)->tiles), \
        (h)->raw_frame_header->tile_cols, (h)->raw_frame_header->tile_rows, (h)->tg_start, (h)->tg_end, \
        (p)->bitstream_size, (size)); \
} while (0)
#endif
