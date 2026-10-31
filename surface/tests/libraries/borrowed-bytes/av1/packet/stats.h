#ifndef VIVE_PACKET_TEST_STATS_H
#define VIVE_PACKET_TEST_STATS_H
#include <stdint.h>
/* Single-threaded receiver instrumentation, outside the Source language ABI. */
void vive_packet_stats_reset(void);
uint64_t vive_packet_stats_calls(void);
uint64_t vive_packet_stats_accepted(void);
uint64_t vive_packet_stats_traps(void);
uint64_t vive_packet_stats_violations(void);
#endif
