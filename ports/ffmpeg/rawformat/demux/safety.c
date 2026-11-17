/* Exercise native allocation/read/disposition boundaries under ASan/UBSan. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include "raw_demux_vive.h"

typedef struct {
    int alloc_status, read_status, reads, shrinks, releases;
    bool live, read_fails, shrink_fails;
} ReadHost;
static ReadHost host;

bool ff_vive_raw_allocate(uint64_t packet, uint64_t size, uint64_t *status)
{
    assert(packet == 17 && size == 257 && !host.live);
    *status = host.alloc_status;
    host.live = !host.alloc_status;
    return true;
}

bool ff_vive_raw_fill(uint64_t io, uint64_t packet, uint64_t size, uint64_t stream, uint64_t *status)
{
    assert(host.live && io == 13 && packet == 17 && size == 257 && stream == 0);
    host.reads++;
    if (host.read_fails)
        return false;
    *status = host.read_status;
    return true;
}

bool ff_vive_raw_shrink(uint64_t packet, uint64_t size)
{
    assert(host.live && packet == 17 && size <= 257);
    if (host.shrink_fails)
        return false;
    host.shrinks++;
    host.live = false;
    return true;
}

bool ff_vive_raw_release(uint64_t packet)
{
    assert(host.live && packet == 17);
    host.releases++;
    host.live = false;
    return true;
}

static void check(int allocation, int read_status, bool failed_read, bool failed_shrink,
                  bool accepted, int reads, int shrinks, int releases)
{
    uint64_t result = 2112;
    host = (ReadHost){.alloc_status=allocation,.read_status=read_status,.read_fails=failed_read,.shrink_fails=failed_shrink};
    assert(vive_raw_partial_packet(13,17,257,&result) == accepted);
    assert(result == (accepted ? (uint64_t)(int64_t)(allocation ? allocation : read_status) : 2112));
    assert(!host.live && host.reads==reads && host.shrinks==shrinks && host.releases==releases);
}

int main(void)
{
    check(-12,0,false,false,true,0,0,0);
    check(0,257,false,false,true,1,1,0);
    check(0,43,false,false,true,1,1,0);
    check(0,0,false,false,true,1,1,0);
    check(0,-5,false,false,true,1,0,1);
    check(0,-541478725,false,false,true,1,0,1);
    check(0,258,false,false,false,1,0,1);
    check(0,0,true,false,false,1,0,1);
    check(0,43,false,true,false,1,0,1);
    uint64_t out[6] = {1,2,3,4,5,6};
    assert(!vive_raw_stream_header(4,25,1,&out[0],&out[1],&out[2],&out[3],&out[4],&out[5]));
    assert(!vive_raw_stream_header(0,25,1,&out[0],&out[0],&out[2],&out[3],&out[4],&out[5]));
    for (int i = 0; i < 6; i++) assert(out[i] == i+1);
    puts("allocation failure preserves status; full/short/zero reads shrink; I/O error/EOF/oversize/failed verbs release; refusals preserve outputs");
}
