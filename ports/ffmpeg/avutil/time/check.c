/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* The only libavutil calls are in this independently linked test executable. */
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avutil.h"
#include "libavutil/mathematics.h"
#include "time_api.h"

static uint64_t scales, exact_scales, rationals, comparisons, stable, deltas, refusals;
static const int modes[] = {0,1,2,3,5,8192,8193,8194,8195,8197};
static const int64_t edges[] = {INT64_MIN, INT64_MIN+1, -(INT64_C(1)<<62), -4294967297,
    INT32_MIN,-7,-1,0,1,2,7,INT32_MAX,2147483648,4294967295,4294967296,
    (INT64_C(1)<<62)-1,INT64_MAX-1,INT64_MAX};
static const uint64_t poison = UINT64_C(0xace02469de13b507);
#define COUNT(a) (sizeof(a)/sizeof((a)[0]))

static void match(const char *kind, const int64_t *args, size_t n, bool ok, uint64_t got, int64_t want)
{
    if (ok && got == (uint64_t)want) return;
    fprintf(stderr,"%s",kind);
    for (size_t i=0;i<n;i++) fprintf(stderr," %"PRId64,args[i]);
    fprintf(stderr," success=%d got=%"PRId64" expected=%"PRId64"\n",ok,(int64_t)got,want);
    exit(1);
}

static void scale(int64_t a,int64_t b,int64_t c,int r)
{
    int64_t args[]={a,b,c,r}; uint64_t got=poison;
    bool ok=vive_av_rescale_rnd(a,b,c,(uint32_t)r,&got);
    match("av_rescale_rnd",args,COUNT(args),ok,got,av_rescale_rnd(a,b,c,(enum AVRounding)r)); scales++;
#if defined(__SIZEOF_INT128__)
    /* Test-only arithmetic oracle, independent of FFmpeg's limb algorithm. */
    unsigned base=(unsigned)r & ~8192u;
    int64_t exact=INT64_MIN;
    if (b>=0 && c>0 && base<=5 && base!=4) {
        if ((r & 8192) && (a==INT64_MAX || a==INT64_MIN)) exact=a;
        else {
            __int128 mag=a==INT64_MIN ? INT64_MAX : (a<0 ? -(__int128)a : a);
            __int128 numerator=mag*b, quotient=numerator/c, remainder=numerator%c;
            if (remainder && (base==1 || (base==2 && a<0) || (base==3 && a>=0) ||
                              (base==5 && 2*remainder>=c))) quotient++;
            if (quotient<=INT64_MAX) exact=a<0 ? -(int64_t)quotient : (int64_t)quotient;
        }
    }
    match("integer oracle",args,COUNT(args),ok,got,exact); exact_scales++;
#endif
}

static int64_t rational(int64_t a,AVRational src,AVRational dst,int r)
{
    int64_t args[]={a,src.num,src.den,dst.num,dst.den,r}; uint64_t got=poison;
    bool ok=vive_av_rescale_q_rnd(a,(uint32_t)src.num,src.den,dst.num,(uint32_t)dst.den,r,&got);
    match("av_rescale_q_rnd",args,COUNT(args),ok,got,av_rescale_q_rnd(a,src,dst,(enum AVRounding)r)); rationals++;
    return (int64_t)got;
}

static void compare(int64_t a,AVRational src,int64_t b,AVRational dst)
{
    int64_t args[]={a,src.num,src.den,b,dst.num,dst.den}; uint64_t got=poison;
    bool ok=vive_av_compare_ts(a,src.num,(uint32_t)src.den,b,(uint32_t)dst.num,dst.den,&got);
    match("av_compare_ts",args,COUNT(args),ok,got,av_compare_ts(a,src,b,dst)); comparisons++;
}

static void add(AVRational tb,int64_t ts,AVRational step,int64_t inc)
{
    int64_t args[]={tb.num,tb.den,ts,step.num,step.den,inc}; uint64_t got=poison;
    bool ok=vive_av_add_stable(tb.num,tb.den,ts,step.num,(uint32_t)step.den,inc,&got);
    match("av_add_stable",args,COUNT(args),ok,got,av_add_stable(tb,ts,step,inc)); stable++;
}

static int64_t delta(AVRational in,int64_t ts,AVRational fs,int dur,int64_t last,AVRational out)
{
    int64_t args[]={in.num,in.den,ts,fs.num,fs.den,dur,last,out.num,out.den};
    uint64_t got=poison,next=poison;
    bool ok=vive_av_rescale_delta(in.num,in.den,ts,fs.num,fs.den,dur,last,out.num,out.den,&got,&next);
    int64_t want=av_rescale_delta(in,ts,fs,dur,&last,out);
    match("av_rescale_delta",args,COUNT(args),ok,got,want);
    match("av_rescale_delta last",args,COUNT(args),ok,next,last); deltas++;
    return last;
}

static void refused(bool ok,uint64_t x,uint64_t y)
{
    if (ok || x!=poison || y!=poison) { fputs("refusal published state\n",stderr); exit(1); }
    refusals++;
}

/* A deterministic corpus of full-width words, including positive overflows. */
static uint64_t state=UINT64_C(0xf31ab0c45e709862);
static uint64_t sample(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; }

static void numeric(void)
{
    const int invalid[]={-1,4,6,7,8196,8198,16384,65535,INT32_MIN};
    for(int a=-32;a<=32;a++) for(int b=-2;b<=9;b++) for(int c=-2;c<=9;c++) {
        for(size_t i=0;i<COUNT(modes);i++) scale(a,b,c,modes[i]);
        for(size_t i=0;i<COUNT(invalid);i++) scale(a,b,c,invalid[i]);
    }
    for(int sn=-2;sn<=3;sn++) for(int sd=-2;sd<=3;sd++) for(int dn=-2;dn<=3;dn++) for(int dd=-2;dd<=3;dd++) {
        AVRational src={sn,sd},dst={dn,dd};
        for(int a=-6;a<=6;a++) {
            for(size_t i=0;i<COUNT(modes);i++) rational(a,src,dst,modes[i]);
            for(int b=-3;b<=3;b++) compare(a,src,b,dst);
        }
    }
    for(size_t i=0;i<COUNT(edges);i++) for(size_t j=0;j<COUNT(edges);j++) for(size_t k=0;k<COUNT(edges);k++)
        for(size_t r=0;r<COUNT(modes);r++) scale(edges[i],edges[j],edges[k],modes[r]);
    const AVRational timebases[]={{1,1000},{1,48000},{1001,24000},{INT_MAX,INT_MAX-1},
        {INT_MAX-1,1},{1,INT_MAX},{INT_MIN,INT_MAX},{INT_MAX,INT_MIN},{0,0}};
    for(size_t i=0;i<COUNT(edges);i++) for(size_t j=0;j<COUNT(timebases);j++) for(size_t k=0;k<COUNT(timebases);k++) {
        for(size_t r=0;r<COUNT(modes);r++) rational(edges[i],timebases[j],timebases[k],modes[r]);
        for(size_t z=0;z<COUNT(edges);z++) compare(edges[i],timebases[j],edges[z],timebases[k]);
    }
    for(unsigned i=0;i<30000;i++) {
        int64_t a=(int64_t)sample(),b=(int64_t)(sample()>>1),c=(int64_t)(sample()>>1)|1;
        scale(a,b,c,modes[i%COUNT(modes)]);
    }
    for(int tn=1;tn<=4;tn++) for(int td=1;td<=4;td++) for(int n=0;n<=4;n++) for(int d=1;d<=4;d++)
        for(int ts=-8;ts<=8;ts++) for(int inc=-5;inc<=5;inc++) add((AVRational){tn,td},ts,(AVRational){n,d},inc);
    const struct { AVRational tb,inc_tb; int64_t inc; } stable_edges[]={
        {{1,1000},{INT_MAX,INT_MAX-2},INT_MAX}, {{1001,30000},{INT_MAX-1,INT_MAX},INT_MAX-1},
        {{1,90000},{123456789,2000000003},2000000007}, {{1,1000},{INT_MAX,INT_MAX-30},UINT64_C(0x100000002)},
        {{1,1},{1,3},-1}, {{1,1000},{0,1},INT64_MIN}, {{1,1000},{1,48000},UINT64_C(0x100000001)}};
    for(size_t i=0;i<COUNT(stable_edges);i++) for(int ts=-127;ts<=127;ts++)
        add(stable_edges[i].tb,ts,stable_edges[i].inc_tb,stable_edges[i].inc);
    for(size_t i=0;i<COUNT(edges);i++) { add((AVRational){1,1000},edges[i],(AVRational){1,1000},1); add((AVRational){1,1},edges[i],(AVRational){1,1},-1); add((AVRational){1,1},edges[i],(AVRational){1,1},-2); add((AVRational){1,1},edges[i],(AVRational){1,48000},1); }
    for(unsigned i=0;i<5000;i++) {
        int n=(int)(sample()%INT_MAX)+1,d=(int)(sample()%INT_MAX)+1,k=(int)(sample()%INT_MAX)+1;
        add((AVRational){1,90000},(int64_t)(sample()%123457)-61728,(AVRational){n,d},k);
    }
    for(int n=1;n<=3;n++) for(int d=1;d<=4;d++) for(int f=1;f<=4;f++) for(int o=1;o<=4;o++)
        for(int dur=0;dur<=3;dur++) for(int ts=-8;ts<=8;ts++) for(int last=-9;last<=9;last++)
            delta((AVRational){n,d},ts,(AVRational){1,f},dur,last,(AVRational){1,o});
    for(size_t i=1;i<COUNT(edges);i++) {
        delta((AVRational){1,1},edges[i],(AVRational){1,1},0,INT64_MIN,(AVRational){1,1});
        delta((AVRational){1,1000},edges[i],(AVRational){1,1},1,INT64_MIN,(AVRational){1,1000});
    }
    const int64_t active_edges[]={INT64_MIN/2+2,-4294967297,4294967297,INT64_MAX/2-2};
    for(size_t i=0;i<COUNT(active_edges);i++) for(int offset=-3;offset<=3;offset++) {
        int64_t ts=active_edges[i];
        int64_t last=av_rescale_q(ts,(AVRational){1,1000},(AVRational){1,1})+offset;
        delta((AVRational){1,1000},ts,(AVRational){1,1},2,last,(AVRational){1,1000000});
    }
    for(int t=-200;t<=200;t++) {
        int64_t last=INT64_MIN;
        for(int i=0;i<67;i++) last=delta((AVRational){1,1000},t+i*21,(AVRational){1,48000},1024,last,(AVRational){1,90000});
    }
    uint64_t x=poison,y=poison; bool ok;
    ok=vive_av_rescale_delta(1,1000,INT64_MIN,1,48000,1,0,1,90000,&x,&y); refused(ok,x,y);
    ok=vive_av_rescale_delta(1,1000,1,1,48000,-1,0,1,90000,&x,&y); refused(ok,x,y);
    ok=vive_av_rescale_delta(1,1000,INT64_MAX,1,48000,1,0,1,90000,&x,&y); refused(ok,x,y);
    ok=vive_av_rescale_delta(1,1,INT64_MAX,1,1,1,INT64_MIN,1,1,&x,&y); refused(ok,x,y);
    ok=vive_av_rescale_delta(1,1000,1,1,48000,1,INT64_MIN,1,1000,&x,&x); refused(ok,x,y);
    ok=vive_av_add_stable(0,1,10,1,1,1,&x); refused(ok,x,y);
    ok=vive_av_add_stable(1,1,10,1,0,1,&x); refused(ok,x,y);
}

static int chains(void)
{
    const struct {
        const char *name; AVRational clock,step; int64_t begin; int samples,updates;
    } cases[]={
        {"48000Hz_1024_to_ms",{1,1000},{1,48000},0,1024,3000},
        {"44100Hz_1024_to_ms",{1,1000},{1,44100},0,1024,4410},
        {"24000_1001_to_90k",{1,90000},{1001,24000},0,1,2400},
        {"cross_zero_24000_1001",{1,90000},{1001,24000},-3003000,1,1600},
        {"beyond_binary64_ticks",{1,90000},{1001,24000},(INT64_C(1)<<40)*15015,1,2400},
    };
    printf("{\"ffmpeg\":\"%s\",\"chains\":[",av_version_info());
    for(size_t j=0;j<COUNT(cases);j++) {
        int64_t value=cases[j].begin, stock=value;
        int64_t n=(int64_t)cases[j].samples*cases[j].step.num*cases[j].clock.den;
        int64_t d=(int64_t)cases[j].step.den*cases[j].clock.num;
        for(int i=1;i<=cases[j].updates;i++) {
            uint64_t got=poison;
            bool ok=vive_av_add_stable(cases[j].clock.num,cases[j].clock.den,value,
                                       cases[j].step.num,cases[j].step.den,cases[j].samples,&got);
            stock=av_add_stable(cases[j].clock,stock,cases[j].step,cases[j].samples);
            int64_t args[]={cases[j].begin,i};
            match(cases[j].name,args,COUNT(args),ok,got,stock);
            value=(int64_t)got;
#if defined(__SIZEOF_INT128__)
            __int128 exact=(__int128)cases[j].begin*d+(__int128)i*n;
            int64_t nearest=(int64_t)(exact<0 ? -((-exact+d/2)/d) : (exact+d/2)/d);
            match("chained exact position",args,COUNT(args),true,value,nearest);
#endif
        }
        int64_t expected=cases[j].begin+(int64_t)cases[j].updates*n/d;
        match("chain endpoint",&cases[j].begin,1,true,value,expected);
        printf("%s{\"name\":\"%s\",\"begin\":%"PRId64",\"updates\":%d,\"vive_end\":%"PRId64
               ",\"stock_end\":%"PRId64",\"exact_end\":%"PRId64"}",
               j?",":"",cases[j].name,cases[j].begin,cases[j].updates,value,stock,expected);
    }
    fputs("],\"delta_duration_words\":[",stdout);
    const uint64_t words[]={UINT64_C(0x100000007),UINT64_C(0xffffffff0000000f),
                            UINT64_C(0x100000000),UINT64_C(0x1ffffffff)};
    for(size_t i=0;i<COUNT(words);i++) {
        uint64_t got=poison,next=poison;
        bool ok=vive_av_rescale_delta(1,1000,73,1,48000,words[i],INT64_MIN,1,90000,&got,&next);
        int32_t duration=(int32_t)(uint32_t)words[i];
        if(duration<0) refused(ok,got,next);
        else {
            int64_t last=INT64_MIN;
            int64_t expected=av_rescale_delta((AVRational){1,1000},73,(AVRational){1,48000},
                                              duration,&last,(AVRational){1,90000});
            match("delta low word",&last,1,ok,got,expected);
            match("delta low word state",&last,1,ok,next,last);
        }
        printf("%s{\"word\":%"PRIu64",\"signed_low32\":%"PRId32",\"accepted\":%s}",
               i?",":"",words[i],duration,ok?"true":"false");
    }
    puts("]}");
    return 0;
}

int main(int argc,char **argv)
{
    if(argc==2 && !strcmp(argv[1],"stable-chains")) return chains();
    if(argc==1) numeric();
    else if(argc==2 && !strcmp(argv[1],"packets")) {
        /* scale num/den, pts, frame duration in ticks, audio sample rate */
        int n,d,rate,samples,stream; int64_t pts,dur,last[2]={INT64_MIN,INT64_MIN},previous[2]={INT64_MIN,INT64_MIN};
        while(scanf("%d%d%d%"SCNd64"%"SCNd64"%d%d",&stream,&n,&d,&pts,&dur,&rate,&samples)==7) {
            AVRational tb={n,d},ns={1,1000000000},hz={1,rate};
            int64_t nanos=rational(pts,tb,ns,AV_ROUND_NEAR_INF|AV_ROUND_PASS_MINMAX);
            rational(pts,tb,hz,AV_ROUND_NEAR_INF|AV_ROUND_PASS_MINMAX);
            rational(dur,tb,ns,AV_ROUND_NEAR_INF);
            if(pts!=INT64_MIN) {
                compare(pts,tb,nanos,ns);
                if(previous[stream]!=INT64_MIN) compare(pts,tb,previous[stream],tb);
                last[stream]=delta(tb,pts,hz,samples,last[stream],ns);
                add(ns,nanos,hz,samples);
            }
            previous[stream]=pts;
        }
    } else return 2;
    printf("{\"libavutil\":%u,\"ffmpeg\":\"%s\",\"rescale\":%"PRIu64",\"wide_integer_oracle\":%"PRIu64",\"rational\":%"PRIu64",\"compare\":%"PRIu64",\"stable\":%"PRIu64",\"delta\":%"PRIu64",\"refusals\":%"PRIu64"}\n",
        avutil_version(),av_version_info(),scales,exact_scales,rationals,comparisons,stable,deltas,refusals);
    return 0;
}
