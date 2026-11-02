#include "packet_read.h"
#include <string.h>
bool ff_vive_packet_read(uint64_t in,uint64_t pkt,uint64_t size,uint64_t *status,uint64_t *flags){
    PcmInput *io=(PcmInput *)(uintptr_t)in;PcmPacket *p=(PcmPacket *)(uintptr_t)pkt;
    const uint64_t available=io->length-io->position,n=size<available?size:available;
    if(n)memcpy(p->data,io->data+io->position,n);io->position+=n;p->size=n;
    *status=n?n:(uint64_t)(int64_t)-541478725;*flags=n && n<size?2:0;return true;
}
bool ff_vive_packet_publish(uint64_t raw,uint64_t flags,uint64_t stream){PcmPacket *p=(PcmPacket *)(uintptr_t)raw;p->flags=flags;p->stream=stream;return true;}
