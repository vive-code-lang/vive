/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavfilter/avfilter.h"
#include "libavfilter/buffersink.h"
#include "libavfilter/buffersrc.h"
#include "libavutil/adler32.h"
#include "libavutil/intfloat.h"

enum { RATE = 8000, SAMPLES = 201 };
static AVFilterContext *observed_filter;
static int tearing_down;

static void detector_log(void *context, int level, const char *fmt, va_list args)
{
    char line[240];
    if (level <= AV_LOG_ERROR) { av_log_default_callback(context,level,fmt,args); return; }
    if (context != observed_filter || level != AV_LOG_INFO) return;
    vsnprintf(line, sizeof(line), fmt, args);
    if (!strncmp(line,"mono_",5) || !strncmp(line,"out_phase_",10))
        printf("%s %s", tearing_down ? "teardown" : "event", line);
}

static void phase_samples(float *data, int final_mono)
{
    for (int n = 0; n < SAMPLES; n++) {
        float l = (n % 13 + 4) * .03125f, r;
        if (n < 24) r = l;
        else if (n < 48) r = -l;
        else if (n < 64) r = 2*l;
        else if (n < 72) l = r = 0;
        else if (n < 96) {
            const uint32_t special[] = {0x7fc00ab3,0xff800005,0x7f800000,0x80000000};
            l = av_int2float(special[n%4]);
            r = n&1 ? -l : l;
        } else if (n < 120) r = (n % 17 - 8) * .046875f;
        else if (n < 144) r = (n & 1 ? -1 : 1) * 0x1p-25f;
        else r = final_mono ? l : -l;
        data[2*n] = l;
        data[2*n+1] = r;
    }
}

static uint32_t picture(const AVFrame *out)
{
    uint32_t sum = 1;
    for (int y=0; y<out->height; y++)
        sum = av_adler32_update(sum, out->data[0]+(size_t)y*out->linesize[0],out->width*4);
    return sum;
}

typedef struct Trace {
    float expected[2*SAMPLES];
    AVFrame *audio_ref, *picture_ref;
    int audio_start, emitted, pictures;
    uint32_t first_picture;
} Trace;

static int read_audio(Trace *t, const AVFrame *out)
{
    const char *keys[] = {"phase","mono_start","mono_end","mono_duration","out_phase_start","out_phase_end",
                          "out_phase_duration"};
    const AVDictionaryEntry *source = av_dict_get(out->metadata,"block",NULL,0);
    if (out->format != AV_SAMPLE_FMT_FLT || out->ch_layout.nb_channels != 2 ||
        out->nb_samples > SAMPLES-t->emitted ||
        memcmp(out->data[0], t->expected+2*t->emitted, (size_t)out->nb_samples*2*sizeof(float)))
        return 1;
    printf("audio pts=%"PRId64" duration=%"PRId64" n=%d source=%s tags=%d",out->pts,out->duration,out->nb_samples,
           source ? source->value : "-", av_dict_count(out->metadata));
    for (size_t i=0; i<sizeof(keys)/sizeof(*keys); i++) {
        char key[80];
        snprintf(key,sizeof(key),"lavfi.aphasemeter.%s",keys[i]);
        const AVDictionaryEntry *entry = av_dict_get(out->metadata,key,NULL,0);
        if (!i && !entry) return 1;
        printf(" %s=%s",keys[i],entry ? entry->value : "-");
    }
    if (t->audio_ref && t->audio_start==t->emitted)
        printf(" alias=%d",t->audio_ref->data[0]==out->data[0]);
    putchar('\n');
    t->emitted += out->nb_samples;
    return 0;
}

static int read_video(Trace *t, const AVFrame *out)
{
    if (out->format != AV_PIX_FMT_RGBA) return 1;
    uint32_t sum = picture(out);
    if (!t->picture_ref) {
        t->first_picture = sum;
        if (!(t->picture_ref=av_frame_clone(out))) return 1;
    } else if (t->picture_ref->data[0] == out->data[0] || picture(t->picture_ref) != t->first_picture) {
        return 1;
    }
    printf("video pts=%"PRId64" duration=%"PRId64" %dx%d %08x\n",out->pts,out->duration,out->width,out->height,sum);
    t->pictures++;
    return 0;
}

static int drain(AVFilterContext **sinks, int sides, AVFrame *out, Trace *t, int done)
{
    for (;;) {
        int seen=0, closed=0;
        for (int side=0; side<sides; side++) {
            int ret = av_buffersink_get_frame(sinks[side],out);
            if (ret == AVERROR_EOF) { closed++; continue; }
            if (ret == AVERROR(EAGAIN)) continue;
            if (ret < 0 || (side ? read_video(t,out) : read_audio(t,out))) return 1;
            av_frame_unref(out);
            seen++;
        }
        if (!seen) return done && closed != sides;
    }
}

static int run(int rounding, int video, int detect)
{
    static const int chunks[]={8,8,8,16,11,5,27,4,17,8,9,13,15,19};
    AVFilterGraph *graph=avfilter_graph_alloc();
    AVFilterContext *src,*meter,*sinks[2]={NULL,NULL};
    AVFrame *in=NULL,*out=av_frame_alloc();
    Trace t={0};
    int written=0,block=0,rc=1,sides=1+video;
    char settings[180];
    if (!graph || !out || fesetround(rounding)) goto end;
    graph->nb_threads=1;
    phase_samples(t.expected,video);
    printf("case %d video=%d detection=%d\n",rounding,video,detect);
    snprintf(settings,sizeof(settings),"video=%d:phasing=%d:r=1000:s=37x19:t=.2:a=90:d=0.001:mpc=%s",
             video,detect,detect ? "cyan" : "none");
    if (avfilter_graph_create_filter(&src,avfilter_get_by_name("abuffer"),NULL,
                                     "sample_fmt=flt:sample_rate=8000:channel_layout=stereo:time_base=1/8000",NULL,graph)<0 ||
        avfilter_graph_create_filter(&meter,avfilter_get_by_name("aphasemeter"),NULL,settings,NULL,graph)<0 ||
        avfilter_graph_create_filter(&sinks[0],avfilter_get_by_name("abuffersink"),NULL,NULL,NULL,graph)<0 ||
        avfilter_link(src,0,meter,0)<0 || avfilter_link(meter,0,sinks[0],0)<0) goto end;
    if (video && (avfilter_graph_create_filter(&sinks[1],avfilter_get_by_name("buffersink"),NULL,NULL,NULL,graph)<0 ||
                  avfilter_link(meter,1,sinks[1],0)<0)) goto end;
    if (avfilter_graph_config(graph,NULL)<0) goto end;
    observed_filter=meter;
    while (written<SAMPLES) {
        int n=chunks[block%(sizeof(chunks)/sizeof(*chunks))];
        char tag[16];
        if (n>SAMPLES-written) n=SAMPLES-written;
        if (!(in=av_frame_alloc())) goto end;
        in->sample_rate=RATE; in->format=AV_SAMPLE_FMT_FLT; in->nb_samples=n;
        in->pts=73+written+(block>=7 ? 47 : 0)-(block==1 ? 8 : 0);
        in->duration=n;
        av_channel_layout_default(&in->ch_layout,2);
        snprintf(tag,sizeof(tag),"%d",block);
        if (av_frame_get_buffer(in,0)<0 || av_dict_set(&in->metadata,"block",tag,0)<0) goto end;
        memcpy(in->data[0],t.expected+2*written,(size_t)n*2*sizeof(float));
        if (block==2) {
            if (!(t.audio_ref=av_frame_clone(in))) goto end;
            t.audio_start=written;
        }
        if (av_buffersrc_write_frame(src,in)<0 || drain(sinks,sides,out,&t,0)) goto end;
        written+=n;block++;
        av_frame_free(&in);
    }
    if (av_buffersrc_write_frame(src,NULL)<0 || drain(sinks,sides,out,&t,1) ||
        t.emitted!=SAMPLES || (video && t.pictures<2)) goto end;
    tearing_down=1;
    avfilter_graph_free(&graph);
    tearing_down=0;
    observed_filter=NULL;
    if (!t.audio_ref || !av_dict_get(t.audio_ref->metadata,"block",NULL,0) ||
        av_dict_get(t.audio_ref->metadata,"lavfi.aphasemeter.phase",NULL,0) ||
        memcmp(t.audio_ref->data[0],t.expected+2*t.audio_start,(size_t)t.audio_ref->nb_samples*2*sizeof(float)) ||
        (video && picture(t.picture_ref)!=t.first_picture)) goto end;
    rc=0;
end:
    if (rc) fprintf(stderr,"aphasemeter mode=%d video=%d detection=%d, %d/%d samples, %d pictures\n",
                    rounding,video,detect,t.emitted,written,t.pictures);
    av_frame_free(&in); av_frame_free(&out);
    av_frame_free(&t.audio_ref); av_frame_free(&t.picture_ref);
    avfilter_graph_free(&graph);
    observed_filter=NULL; tearing_down=0;
    return rc;
}

int main(void)
{
    const int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    av_log_set_level(AV_LOG_INFO);
    av_log_set_callback(detector_log);
    for (size_t i=0;i<sizeof(modes)/sizeof(*modes);i++)
        for (int video=0;video<2;video++)
            for (int detect=0;detect<2;detect++)
                if (run(modes[i],video,detect)) return 1;
    return 0;
}
