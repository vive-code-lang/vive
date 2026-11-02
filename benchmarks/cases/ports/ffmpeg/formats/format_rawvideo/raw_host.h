#pragma once
#include <stdbool.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct { const uint8_t *src; uint8_t *dst; uint64_t n, cap, pos, cursor, rows, skips; } RawJob;
bool vrv_get_packet(uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vrv_new_packet(uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vrv_read_row(uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vrv_skip(uint64_t,uint64_t);
bool vrv_zero(uint64_t,uint64_t,uint64_t);
#ifdef __cplusplus
}
#endif
