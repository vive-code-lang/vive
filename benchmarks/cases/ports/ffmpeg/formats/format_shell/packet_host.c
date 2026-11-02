#include "packet_host.h"
#include <stdlib.h>
#include <string.h>
static _Thread_local ShellStats stats;
static _Thread_local uint64_t fail_at = UINT64_MAX;

void format_shell_fixture(ShellStats *snapshot,uint64_t next_failure) {
    *snapshot=stats; fail_at=next_failure;
}
bool vp_open(uint64_t *out) { memset(&stats,0,sizeof(stats)); *out=1; return true; }
bool vp_info(uint64_t demux) { (void)demux; return true; }
bool vp_close(uint64_t demux) { (void)demux; return true; }
bool vp_alloc(uint64_t *out) {
    uint64_t *packet=malloc(sizeof(*packet));
    if (!packet) return false;
    ++stats.allocs; *out=(uintptr_t)packet; return true;
}
bool vp_read(uint64_t demux,uint64_t packet,uint64_t *error) {
    (void)demux;
    if (stats.reads==fail_at) { *error=5; return false; }
    if (stats.reads==110) { *error=0; return false; }
    *(uint64_t *)(uintptr_t)packet=stats.reads++; return true;
}
bool vp_fields(uint64_t packet,uint64_t *stream,uint64_t *pts,uint64_t *dts,
               uint64_t *duration,uint64_t *size,uint64_t *flags) {
    const uint64_t i=*(uint64_t *)(uintptr_t)packet, cycle=i/11, phase=i%11;
    *stream=phase!=0;
    *pts=phase ? (cycle*10+phase-1)*4 : cycle*40;
    *dts=*pts; *duration=phase ? 4 : 40;
    *size=phase ? 256 : 1536; *flags=1;
    return true;
}
bool vp_unref(uint64_t packet) { *(uint64_t *)(uintptr_t)packet=UINT64_MAX; ++stats.unrefs; return true; }
bool vp_free(uint64_t packet) { free((void *)(uintptr_t)packet); ++stats.frees; return true; }
bool vp_write(uint64_t ordinal,uint64_t stream,uint64_t pts,uint64_t dts,uint64_t duration,uint64_t size,uint64_t flags) {
    ++stats.rows; stats.digest+=ordinal+3*stream+5*pts+7*dts+11*duration+13*size+17*flags; return true;
}
