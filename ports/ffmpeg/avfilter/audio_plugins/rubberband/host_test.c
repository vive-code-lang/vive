/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "rubberband_host.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

typedef struct TestHost {
    uint64_t engine, fresh, released, flags, ratio, pitch, tempo_option, pitch_option, demand;
    unsigned option_updates, queued, consumed_samples, freed, tagged_count, allocations, ready, requests;
    int command, downstream, input, available, actual, delivery;
    bool acknowledged, final, refuse_frame, want;
    uint64_t incoming_status, upstream, input_pts, output_pts, end_code, end_pts;
} TestHost;
static TestHost t;
static const uint64_t missing=UINT64_C(1)<<63, eof=(uint64_t)(int64_t)-541478725,
                      oom=(uint64_t)(int64_t)-12, idle=(uint64_t)(int64_t)-12345;
static uint64_t bits(double d) { uint64_t x; memcpy(&x,&d,sizeof x); return x; }

bool vrb_new(uint64_t rate,uint64_t channels,uint64_t flags,uint64_t ratio,uint64_t pitch,uint64_t *h)
{
    assert(rate==48000 && channels==2);
    t.flags=flags; t.ratio=ratio; t.pitch=pitch; *h=t.fresh; return true;
}
bool vrb_bind(uint64_t host,uint64_t h) { t.engine=h; return true; }
bool vrb_delete(uint64_t h) { t.released=h; return true; }
bool vrb_required(uint64_t h,uint64_t *n) { assert(t.engine==h); *n=t.demand; return true; }
bool vrb_option(uint64_t command,uint64_t *status) { *status=t.command; return true; }
bool vrb_scales(uint64_t host,uint64_t *tempo,uint64_t *pitch) { *tempo=t.tempo_option; *pitch=t.pitch_option; return true; }
bool vrb_ratio(uint64_t h,uint64_t ratio) { t.ratio=ratio; ++t.option_updates; return true; }
bool vrb_pitch(uint64_t h,uint64_t pitch) { t.pitch=pitch; ++t.option_updates; return true; }

bool vrb_downstream(uint64_t host,uint64_t *code) { *code=t.downstream; return true; }
bool vrb_upstream(uint64_t host,uint64_t code) { t.upstream=code; return true; }
bool vrb_consume(uint64_t host,uint64_t demand,uint64_t *code,uint64_t *frame)
{ assert(demand==t.demand); *code=t.input; *frame=t.input>0 ? 11 : 0; return true; }
bool vrb_ack(uint64_t host,uint64_t *valid,uint64_t *code) { *valid=t.acknowledged; *code=t.incoming_status; return true; }
bool vrb_frame_info(uint64_t frame,uint64_t *count,uint64_t *pts)
{ assert(frame==11); *count=t.consumed_samples; *pts=t.input_pts; return true; }
bool vrb_process(uint64_t h,uint64_t frame,uint64_t count,uint64_t final)
{ assert(frame==11 && count==t.consumed_samples); t.final=final; return true; }
bool vrb_available(uint64_t h,uint64_t *count) { *count=t.available; return true; }
bool vrb_allocate(uint64_t host,uint64_t count,uint64_t *frame)
{ assert(count==(unsigned)t.available); ++t.allocations; *frame=42; return !t.refuse_frame; }
bool vrb_frame_pts(uint64_t frame,uint64_t pts) { assert(frame==42); t.output_pts=pts; return true; }
bool vrb_retrieve(uint64_t h,uint64_t frame,uint64_t count,uint64_t *actual)
{ assert(frame==42 && count==(unsigned)t.available); *actual=t.actual; return true; }
bool vrb_frame_count(uint64_t frame,uint64_t count) { assert(frame==42); t.tagged_count=count; return true; }
bool vrb_free(uint64_t frame) { assert(frame==11); ++t.freed; return true; }
bool vrb_send(uint64_t host,uint64_t frame,uint64_t *code) { assert(frame==42); *code=t.delivery; return true; }
bool vrb_queued(uint64_t host,uint64_t *count) { *count=t.queued; return true; }
bool vrb_ready(uint64_t host) { ++t.ready; return true; }
bool vrb_end(uint64_t host,uint64_t code,uint64_t pts) { t.end_code=code; t.end_pts=pts; return true; }
bool vrb_wanted(uint64_t host,uint64_t *yes) { *yes=t.want; return true; }
bool vrb_request(uint64_t host) { ++t.requests; return true; }

static void configure(uint8_t stream[40])
{
    uint64_t flags, code;
    assert(vive_rubberband_options(0,0x100,0x40,4,0,0x10000,0x20000000,0,1,&flags));
    assert(flags==0x20010145);
    t=(TestHost){.fresh=64,.demand=257};
    assert(vive_rubberband_config(1,stream,40,33,48000,2,flags,bits(1.75),bits(.625),missing,oom,&code));
    assert(!code && t.released==33 && t.engine==64 && t.flags==flags);
    assert(t.ratio==bits(1./1.75) && t.pitch==bits(.625));
    t.command=-34;
    assert(vive_rubberband_command(1,2,stream,40,64,&code) && (int64_t)code==-34 && !t.option_updates);
    t.command=0; t.tempo_option=bits(.625); t.pitch_option=bits(1.75); t.demand=29;
    assert(vive_rubberband_command(1,2,stream,40,64,&code) && !code);
    assert(t.option_updates==2 && t.ratio==bits(1./.625) && t.pitch==bits(1.75));
}
static uint64_t activate(uint8_t stream[40])
{
    uint64_t code;
    assert(vive_rubberband_activate(1,stream,40,t.engine,48000,1,1000,missing,eof,oom,idle,&code));
    return code;
}
int main(void)
{
    uint8_t stream[40]={0}, retry[40]={0};
    uint64_t code;
    configure(stream);
    t.downstream=-75;
    assert(!activate(stream) && (int64_t)t.upstream==-75);
    t.downstream=0; t.acknowledged=true; t.incoming_status=(uint64_t)(int64_t)-5;
    assert(activate(stream)==idle && !t.end_code);
    t.want=true;
    assert(!activate(stream) && t.requests==1);

    t.input=1; t.consumed_samples=23; t.input_pts=missing; t.queued=29;
    assert(!activate(stream) && t.freed==1 && t.ready==1 && t.requests==2);
    t.input_pts=(uint64_t)(int64_t)-32; t.available=4; t.refuse_frame=true;
    assert(activate(stream)==oom && t.freed==2 && t.ready==1 && t.allocations==1);
    t.input_pts=541; t.refuse_frame=false; t.available=75; t.actual=72; t.delivery=-74;
    assert((int64_t)activate(stream)==-74 && t.freed==3 && t.ready==2);
    assert((int64_t)t.output_pts==-32 && t.tagged_count==72);
    t.incoming_status=eof; t.available=3; t.actual=2; t.delivery=0;
    assert(activate(stream)==2 && t.final && !t.end_code && t.freed==4);
    /* The previous 72 retrieved samples round to 2 ms, including a rejected delivery. */
    assert((int64_t)t.output_pts==-30 && t.tagged_count==2);
    t.input=0; t.acknowledged=false;
    assert(!activate(stream) && t.end_code==eof && (int64_t)t.end_pts==-30);
    t.input=1; t.available=-1;
    assert((int64_t)activate(stream)==-1 && t.freed==5);

    configure(retry);
    t.input=-11; t.acknowledged=true; t.incoming_status=eof;
    assert((int64_t)activate(retry)==-11 && !t.end_code);
    t.input=0; t.acknowledged=false;
    assert(!activate(retry) && t.end_code==eof);
    t.fresh=0;
    assert(vive_rubberband_config(1,retry,40,64,48000,2,1,bits(1.),bits(1.),missing,oom,&code));
    assert(code==oom && t.released==64 && !t.engine);
    t.released=0;
    assert(vive_rubberband_close(0) && !t.released);
    assert(vive_rubberband_close(91) && t.released==91);
    puts("engine replacement/refusal, commands, clock rounding, frame ownership, final input and status forwarding passed");
    return 0;
}
