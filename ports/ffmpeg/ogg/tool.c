/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "stream.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static bool report(void *unused,uint32_t serial,uint64_t pts,uint64_t duration,uint64_t granule,
                   const uint8_t *packet,size_t len) {
    (void)unused; (void)packet;
    return printf("%" PRIu32 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %zu\n",
                  serial,pts,duration,granule,len)>0 && !fflush(stdout);
}

int main(int argc,char **argv) {
    if (argc!=6) {
        fputs("usage: ogg-flac mux|mux1|mux0|demux|decode|packets|audio-packets|stream-packets input output stream-or-serial strict|default\n",stderr);
        fputs("       ogg-flac mux2 first-input second-input output first-serial\n",stderr);
        return 2;
    }
    if (!strcmp(argv[1],"mux2")) {
        char *end;
        unsigned long serial=strtoul(argv[5],&end,10);
        if (!*argv[5] || *end || serial>UINT32_MAX) return 2;
        FILE *inputs[2],*out;
        inputs[0]=!strcmp(argv[2],"-")?stdin:fopen(argv[2],"rb");
        inputs[1]=!strcmp(argv[3],"-")?stdin:fopen(argv[3],"rb");
        out=!strcmp(argv[4],"-")?stdout:fopen(argv[4],"wb");
        bool ok=inputs[0] && inputs[1] && out && inputs[0]!=inputs[1] &&
                ogg_flac_mux_many(inputs,2,out,(uint32_t)serial);
        for (unsigned i=0;i<2;i++)
            if (inputs[i] && inputs[i]!=stdin && fclose(inputs[i])) ok=false;
        if (out && fclose(out)) ok=false;
        return ok?0:1;
    }
    bool strict=!strcmp(argv[5],"strict");
    if (!strict && strcmp(argv[5],"default")) return 2;
    char *end;
    unsigned long track=strtoul(argv[4],&end,10);
    if (!*argv[4] || *end || track>UINT32_MAX) return 2;
    FILE *in=!strcmp(argv[2],"-")?stdin:fopen(argv[2],"rb");
    if (!in) return 1;
    bool audio=!strcmp(argv[1],"audio-packets"), absolute=!strcmp(argv[1],"stream-packets");
    bool trace=audio || absolute || !strcmp(argv[1],"packets");
    FILE *out=trace?NULL:!strcmp(argv[3],"-")?stdout:fopen(argv[3],"wb");
    bool ok=false;
    if (!out && !trace) goto done;
    if (!strcmp(argv[1],"mux")) ok=ogg_flac_mux(in,out,(uint32_t)track);
    else if (!strcmp(argv[1],"mux1") || !strcmp(argv[1],"mux0"))
        ok=ogg_flac_mux_duration(&in,1,out,(uint32_t)track,argv[1][3]=='1');
    else if (audio || absolute) {
        struct OggReader *r=NULL;
        struct OggSelected selected;
        ok=ogg_flac_open(in,audio ? OGG_AUDIO_INDEX : OGG_STREAM_INDEX,track,strict,&r,&selected)==OGG_ADMITTED &&
           ogg_flac_read(r,NULL,OGG_NATIVE_FLAC,report,NULL,NULL);
        ogg_flac_close(r);
    } else if (trace || !strcmp(argv[1],"demux") || !strcmp(argv[1],"decode"))
        ok=ogg_flac_demux(in,out,track,strict,
                         !strcmp(argv[1],"decode")?OGG_PCM:OGG_NATIVE_FLAC,trace?report:NULL,NULL);
done:
    if (out && fclose(out)) ok=false;
    if (in!=stdin && fclose(in)) ok=false;
    return ok?0:1;
}
