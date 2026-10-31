/* Preserve the original packet caller; add observable leaf-use counters. */
#include <inttypes.h>
#include <stdio.h>
#ifndef VIVE_STOCK_PACKET
#include "stats.h"
#endif

extern int packet_original_main(int,char **);

int main(int argc,char **argv) {
#ifndef VIVE_STOCK_PACKET
    vive_packet_stats_reset();
#endif
    int result=packet_original_main(argc,argv);
#ifdef VIVE_STOCK_PACKET
    puts("{\"calls\":0,\"accepted\":0,\"traps\":0,\"violations\":0}");
#else
    printf("{\"calls\":%" PRIu64 ",\"accepted\":%" PRIu64 ",\"traps\":%" PRIu64 ",\"violations\":%" PRIu64 "}\n",
        vive_packet_stats_calls(),vive_packet_stats_accepted(),vive_packet_stats_traps(),vive_packet_stats_violations());
#endif
    return result;
}
