/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <pulse/pulseaudio.h>
#include "libavdevice/avdevice.h"
#include "libavdevice/pulse_audio_common.h"
#include "libavutil/opt.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int ids[4];
#define M ((pa_mainloop*)&ids[0])
#define API ((pa_mainloop_api*)&ids[1])
#define C ((pa_context*)&ids[2])
#define O ((pa_operation*)&ids[3])
static int loops,contexts,operations,mode,state,opticks,stage,fail_iterate,connect_fail;
static pa_context_notify_cb_t state_cb;
static void *state_data,*cb_data;
static pa_source_info_cb_t sources;
static pa_sink_info_cb_t sinks;
static pa_server_info_cb_t server;
static void must(int yes,const char *why){if(!yes){fprintf(stderr,"pulse query: %s\n",why);exit(1);}}

pa_mainloop *pa_mainloop_new(void){if(mode==2)return NULL;loops++;return M;}
void pa_mainloop_free(pa_mainloop *m){must(m==M && loops==1,"free loop");loops--;}
pa_mainloop_api *pa_mainloop_get_api(pa_mainloop *m){must(m==M,"get API");return mode==3?NULL:API;}
pa_context *pa_context_new(pa_mainloop_api *api,const char *description)
{
    must(api==API,"context API");
    if(mode==4)return NULL;
    contexts++;state=PA_CONTEXT_UNCONNECTED;
    return C;
}
void pa_context_set_state_callback(pa_context *c,pa_context_notify_cb_t cb,void *data)
{must(c==C,"state callback");state_cb=cb;state_data=data;}
int pa_context_connect(pa_context *c,const char *addr,pa_context_flags_t flags,const pa_spawn_api *api)
{
    must(c==C && addr && !strcmp(addr,"vive-generated-server"),"only generated server connects");
    if(mode==5)return -1;
    state=PA_CONTEXT_CONNECTING;return 0;
}
pa_context_state_t pa_context_get_state(const pa_context *c){must(c==C,"context state");return state;}
void pa_context_disconnect(pa_context *c){must(c==C && !state_cb,"callback detached during teardown");}
void pa_context_unref(pa_context *c){must(contexts==1 && c==C,"free context");contexts--;}
static pa_operation *op(int which,void *data)
{
    stage=which;cb_data=data;opticks=0;
    if(mode==8 || (mode==9 && stage==2))return NULL;
    operations++;return O;
}
pa_operation *pa_context_get_source_info_list(pa_context *c,pa_source_info_cb_t cb,void *data)
{sources=cb;sinks=NULL;return op(1,data);}
pa_operation *pa_context_get_sink_info_list(pa_context *c,pa_sink_info_cb_t cb,void *data)
{sinks=cb;sources=NULL;return op(1,data);}
pa_operation *pa_context_get_server_info(pa_context *c,pa_server_info_cb_t cb,void *data)
{server=cb;return op(2,data);}
pa_operation_state_t pa_operation_get_state(const pa_operation *p)
{must(p==O && operations==1,"live query operation");return !opticks?PA_OPERATION_RUNNING:mode==7?PA_OPERATION_CANCELLED:PA_OPERATION_DONE;}
void pa_operation_unref(pa_operation *p){must(p==O && operations==1,"release operation");operations--;}
int pa_mainloop_iterate(pa_mainloop *m,int block,int *status)
{
    must(m==M && block,"step private loop");
    if(mode==10 && operations)return -1;
    if(state==PA_CONTEXT_CONNECTING) {
        state=mode==6?PA_CONTEXT_FAILED:PA_CONTEXT_READY;
        if(state_cb)state_cb(C,state_data);
        return 0;
    }
    must(operations,"pending callback");opticks++;
    if(mode==7)return 0;
    if(stage==2) {
        pa_server_info info={.default_sink_name=mode==11?NULL:"speaker-b",
                             .default_source_name=mode==11?NULL:"source-b"};
        server(C,&info,cb_data);
    } else if(sinks) {
        pa_sink_info a={.name="speaker-a",.description="Synth A"},b={.name="speaker-b",.description="Synth B"};
        sinks(C,&a,0,cb_data);sinks(C,&b,0,cb_data);sinks(C,NULL,1,cb_data);
    } else {
        pa_source_info a={.name="source-a",.description="Source A"},b={.name="source-b",.description="Source B"};
        sources(C,&a,0,cb_data);sources(C,&b,0,cb_data);sources(C,NULL,1,cb_data);
    }
    return 0;
}
static void list(int output,int test,int expected)
{
    mode=test;AVDeviceInfoList *list=NULL;AVDictionary *opts=NULL;
    av_dict_set(&opts,"server","vive-generated-server",0);
    int n=output?avdevice_list_output_sinks(av_guess_format("pulse",NULL,NULL),NULL,opts,&list):
                 avdevice_list_input_sources(av_find_input_format("pulse"),NULL,opts,&list);
    av_dict_free(&opts);
    must(n==expected,"enumeration result");
    if(n>0) {
        must(list->default_device==(test==11?-1:1),"default source or sink index");
        for(int i=0;i<n;i++)printf("%s %s\n",list->devices[i]->device_name,list->devices[i]->device_description);
        avdevice_free_list_devices(&list);
    } else must(!list,"partial list released");
    must(!contexts && !loops && !operations,"query resources released");
    printf("list %d %d -> %d\n",output,test,n);
}
int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    avdevice_register_all();
    if(!strcmp(argv[1],"paired")) {
        list(0,0,2);list(1,0,2);
        for(int m=2;m<=7;m++)list(1,m,m==2||m==4?AVERROR(ENOMEM):AVERROR_EXTERNAL);
    } else {
        list(0,8,AVERROR_EXTERNAL);list(1,9,AVERROR_EXTERNAL);list(0,10,AVERROR_EXTERNAL);list(1,11,2);
        mode=0;pa_mainloop *m=NULL;pa_context *c=NULL;
        must(ff_pulse_audio_connect_context(&m,&c,"vive-generated-server","test")==0,"direct public connection");
        must(!state_cb,"connection returning to caller leaves no stack callback");
        ff_pulse_audio_disconnect_context(&m,&c);
        must(!m && !c && !contexts && !loops,"disconnect clears ownership");
    }
    return 0;
}
