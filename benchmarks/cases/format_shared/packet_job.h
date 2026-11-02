#pragma once
#include <stdbool.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct FormatEvent { uint64_t at, size, extra, kind; } FormatEvent;
typedef struct FormatJob {
    uint64_t count, fail_at;
    FormatEvent events[16];
} FormatJob;
bool ff_vive_hevc_grow_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vvc_grow_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_annexb_save(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#ifdef __cplusplus
}
#endif
