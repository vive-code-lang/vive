/* Public checked ABI tests. Link just the emitted timing/option translation
 * units; an unchanged sentinel on refusal means the scalar was unpublished. */
#include "source.h"
bool vive_play_event_range(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_play_allowed(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
#include <assert.h>
#include <inttypes.h>
#include <string.h>

#define SENT UINT64_C(0xabcdef9876543210)
#define U64_MAX UINT64_MAX
static unsigned passed;
#define CHECK(expr) do { assert(expr); ++passed; } while(0)
#ifdef VIVE_PLAY_VIDEO
bool vive_play_video_stamp(uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_play_video_seek_tick(uint64_t,uint64_t,uint64_t,uint64_t*);
#endif
int main(void) {
    uint64_t n,a,b,c;
    struct { uint64_t rate,period,packet; } periods[]={
        {8000,512,512},{11025,512,1024},{15400,1024,1024},
        {32000,2048,2048},{44100,2048,4096},{48000,2048,4096},{96000,4096,8192}};
    for(size_t i=0;i<sizeof periods/sizeof *periods;i++) {
        CHECK(vive_play_audio_layout(periods[i].rate,2,&a,&b,&c) && a==periods[i].period &&
              b==periods[i].packet && c==4);
    }
    a=b=c=SENT;
    CHECK(!vive_play_audio_layout(0,1,&a,&b,&c) && a==SENT && b==SENT && c==SENT);
    CHECK(!vive_play_audio_layout(8000,9,&a,&b,&c) && a==SENT && b==SENT && c==SENT);
    CHECK(!vive_play_audio_layout(65536*30,2,&a,&b,&c) && a==SENT && b==SENT && c==SENT);
    CHECK(!vive_play_audio_layout(8000,2,&a,&a,&c) && a==SENT && c==SENT);
    CHECK(vive_play_audio_tick(0,0,512,512,8000,&a,&b,&c) && a==0 && b==0 && (int64_t)c==-128000);
    CHECK(vive_play_audio_tick(1000,10,512,512,8000,&a,&b,&c) && a==10 && b==1010 && (int64_t)c==-1750);
    CHECK(vive_play_audio_tick(1400,2000,512,512,8000,&a,&b,&c) && a==512 && b==1912 && c==111000);
    a=b=c=SENT;
    CHECK(!vive_play_audio_tick(INT64_MAX,1,1,512,8000,&a,&b,&c) && a==SENT && b==SENT && c==SENT);
    CHECK(!vive_play_audio_tick(0,1,1,0,8000,&a,&b,&c) && a==SENT && b==SENT && c==SENT);
    CHECK(!vive_play_audio_tick(0,1,1,512,0,&a,&b,&c) && a==SENT && b==SENT && c==SENT);
    CHECK(!vive_play_audio_tick(0,1,1,512,0,&a,NULL,&c) && a==SENT && c==SENT);
    CHECK(vive_play_audio_drain(1,10,2,&a,&b) && a==0 && b==0);
    CHECK(vive_play_audio_drain(0,0,1,&a,&b) && a==0 && b==0);
    CHECK(vive_play_audio_drain(1,0,0,&a,&b) && a==1 && b==0);
    CHECK(vive_play_audio_drain(1,0,1,&a,&b) && a==2 && b==1);
    CHECK(vive_play_audio_drain(1,0,2,&a,&b) && a==2 && b==1);
    a=b=SENT;
    CHECK(!vive_play_audio_drain(2,0,0,&a,&b) && a==SENT && b==SENT);
    CHECK(!vive_play_audio_drain(1,0,3,&a,&b) && a==SENT && b==SENT);
    CHECK(vive_play_seek_frame(187,8000,&a) && a==1);
    CHECK(vive_play_seek_frame(188,8000,&a) && a==2);
    CHECK(vive_play_wave_seek_bound(4096,4096,512,&a) && a==4096);
    CHECK(vive_play_wave_seek_bound(4097,4096,512,&a) && a==3584);
    CHECK(vive_play_wave_seek_bound(1,0,512,&a) && a==0);
    CHECK(vive_play_allowed(512,8000,1,0,64000,&a) && a==1);
    CHECK(vive_play_allowed(513,8000,1,0,64000,&a) && a==0);
    CHECK(vive_play_allowed(1500,8000,1,64,U64_MAX,&a) && a==1);
    a=SENT;
    CHECK(!vive_play_allowed(0,8000,1,INT64_MAX,1,&a) && a==SENT);
    CHECK(!vive_play_allowed(0,8000,1,U64_MAX,0,&a) && a==SENT);
    struct { const char *text;uint64_t value; } durations[]={
        {"0",0},{"64ms",64000},{"64000us",64000},{"0.0001875",187},{"1.25ms",1250},
        {"1.9us",1},{"00:00:00.512",512000},{"01:02:03.005",3723005000},{"59:59",3599000000},
        {"9223372036854.775807",INT64_MAX}};
    for(size_t i=0;i<sizeof durations/sizeof *durations;i++) {
        const char *t=durations[i].text;
        CHECK(vive_play_duration((const uint8_t*)t,strlen(t),&n) && n==durations[i].value);
    }
    const char *bad[]={"", "x", "00:60", "-1", "01::01", "9223372036854.775808", "17usx"};
    for(size_t i=0;i<sizeof bad/sizeof *bad;i++) { n=SENT; CHECK(!vive_play_duration((const uint8_t*)bad[i],strlen(bad[i]),&n) && n==SENT); }
#ifdef VIVE_PLAY_VIDEO
    CHECK(vive_play_video_stamp(29,30000,1001,&n) && n==967633);
    CHECK(vive_play_video_seek_tick(967633,30000,1001,&n) && n==29);
    CHECK(vive_play_allowed(1,10,1,0,100000,&n) && n==1);
    CHECK(vive_play_allowed(1,10,1,0,99999,&n) && n==0);
    CHECK(vive_play_event_range(3,10,1,0,300000,&n) && n==2);
    CHECK(vive_play_allowed(3,10,1,0,300000,&n) && n==0);
    CHECK(vive_play_allowed(100,30000,1001,1,U64_MAX,&n) && n==1);
    n=SENT;
    CHECK(!vive_play_video_stamp(1,0,1,&n) && n==SENT);
    CHECK(!vive_play_video_seek_tick(1,1,0,&n) && n==SENT);
    CHECK(!vive_play_allowed(1,1,1,INT64_MAX,2,&n) && n==SENT);
#endif
    printf("%u checked clock, seek, drain, duration and ABI cases\n",passed);
    return 0;
}
