#include "packet_host.h"
extern "C" bool cpp_format_shell(uint64_t selected,uint64_t limit,uint64_t *result) {
    uint64_t demux,packet,count=0;
    if (!vp_open(&demux)) return false;
    bool ok=vp_info(demux);
    if (ok && limit) {
        ok=vp_alloc(&packet);
        if (ok) {
            while (ok && count<limit) {
                uint64_t error,stream,pts,dts,duration,size,flags;
                if (!vp_read(demux,packet,&error)) { ok=error==0; break; }
                ok=vp_fields(packet,&stream,&pts,&dts,&duration,&size,&flags);
                if (!vp_unref(packet)) ok=false;
                if (ok && (selected==UINT64_MAX || selected==stream)) {
                    ok=vp_write(count,stream,pts,dts,duration,size,flags); ++count;
                }
            }
            if (!vp_free(packet)) ok=false;
        }
    }
    if (!vp_close(demux)) ok=false;
    if (ok) *result=count;
    return ok;
}
