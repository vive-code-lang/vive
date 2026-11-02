#pragma once
#include <stdint.h>
#include <stdbool.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct ShellStats { uint64_t allocs, frees, reads, unrefs, rows, digest; } ShellStats;
void format_shell_fixture(ShellStats *, uint64_t);
bool vp_open(uint64_t *);
bool vp_info(uint64_t);
bool vp_close(uint64_t);
bool vp_alloc(uint64_t *);
bool vp_read(uint64_t,uint64_t,uint64_t *);
bool vp_fields(uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vp_unref(uint64_t);
bool vp_free(uint64_t);
bool vp_write(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
#ifdef __cplusplus
}
#endif
