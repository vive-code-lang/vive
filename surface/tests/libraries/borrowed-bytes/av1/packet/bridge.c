/* Explicit Source value -> existing raw header value ABI; not FFmpeg output stores. */
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "value-results/vive_av1_sized_obu_header.h"
#include "stats.h"

#ifdef VIVE_SURFACE_PACKET
extern bool vive_surface_header(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
#else
extern struct vive_av1_sized_obu_header_result
vive_av1_sized_obu_header_core(const uint8_t *,size_t);
#endif

static uint64_t calls,accepted,traps,violations;

void vive_packet_stats_reset(void) { calls=accepted=traps=violations=0; }
uint64_t vive_packet_stats_calls(void) { return calls; }
uint64_t vive_packet_stats_accepted(void) { return accepted; }
uint64_t vive_packet_stats_traps(void) { return traps; }
uint64_t vive_packet_stats_violations(void) { return violations; }

struct vive_av1_sized_obu_header_result
vive_av1_sized_obu_header(const uint8_t *input,size_t length) {
    calls++;
#ifdef VIVE_SURFACE_PACKET
    uint64_t tag=UINT64_MAX,span=UINT64_MAX-1,payload=UINT64_MAX-2,kind=UINT64_MAX-3;
    if (!vive_surface_header(input,length,&tag,&span,&payload,&kind)) {
        traps++;
        if (tag!=UINT64_MAX || span!=UINT64_MAX-1 || payload!=UINT64_MAX-2 || kind!=UINT64_MAX-3) violations++;
        return (struct vive_av1_sized_obu_header_result){0};
    }
    if (tag==0) {
        if (span || payload || kind) violations++;
        return (struct vive_av1_sized_obu_header_result){0};
    }
    if (tag!=1) {
        violations++;
        return (struct vive_av1_sized_obu_header_result){0};
    }
    struct vive_av1_sized_obu_header_result result={true,span,payload,kind};
#else
    struct vive_av1_sized_obu_header_result result=vive_av1_sized_obu_header_core(input,length);
#endif
    accepted+=result.ok;
    return result;
}
