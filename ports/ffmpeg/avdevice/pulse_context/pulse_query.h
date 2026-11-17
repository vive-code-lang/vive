/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_pctx.h>
typedef struct {
    pa_mainloop *loop;
    pa_mainloop_api *api;
    pa_context *context;
    const char *server,*description;
} PulseConnection;
static PulseConnection *connection(uint64_t h) {return (void *)(uintptr_t)h;}
bool ff_pctx_loop(uint64_t h,uint64_t *ok) {PulseConnection *j=connection(h);j->loop=pa_mainloop_new();*ok=j->loop!=NULL;return true;}
bool ff_pctx_api(uint64_t h,uint64_t *ok) {PulseConnection *j=connection(h);j->api=pa_mainloop_get_api(j->loop);*ok=j->api!=NULL;return true;}
bool ff_pctx_context(uint64_t h,uint64_t *ok)
{PulseConnection *j=connection(h);j->context=pa_context_new(j->api,j->description);*ok=j->context!=NULL;return true;}
bool ff_pctx_dial(uint64_t h,uint64_t *ok)
{PulseConnection *j=connection(h);*ok=pa_context_connect(j->context,j->server,0,NULL)>=0;return true;}
bool ff_pctx_poll_context(uint64_t h,uint64_t *state)
{return vive_pctx_state(pa_context_get_state(connection(h)->context),PA_CONTEXT_READY,PA_CONTEXT_FAILED,PA_CONTEXT_TERMINATED,state);}
bool ff_pctx_step(uint64_t h,uint64_t *ok){*ok=pa_mainloop_iterate(connection(h)->loop,1,NULL)>=0;return true;}
bool ff_pctx_drop_context(uint64_t h)
{
    PulseConnection *j=connection(h);
    if(j->context){pa_context_set_state_callback(j->context,NULL,NULL);pa_context_disconnect(j->context);pa_context_unref(j->context);}
    j->context=NULL;return true;
}
bool ff_pctx_drop_loop(uint64_t h)
{PulseConnection *j=connection(h);if(j->loop)pa_mainloop_free(j->loop);j->loop=NULL;return true;}
int ff_pulse_audio_connect_context(pa_mainloop **loop,pa_context **context,const char *server,const char *description)
{
    PulseConnection j={.server=server,.description=description};uint64_t code;
    bool ok=vive_pctx_connect((uintptr_t)&j,AVERROR(ENOMEM),AVERROR_EXTERNAL,&code);
    *loop=j.loop;*context=j.context;return ok?(int)code:AVERROR_BUG;
}
void ff_pulse_audio_disconnect_context(pa_mainloop **loop,pa_context **ctx)
{
    PulseConnection j={.loop=*loop,.context=*ctx};
    vive_pctx_disconnect((uintptr_t)&j);*loop=NULL;*ctx=NULL;
}
typedef struct {
    PulseConnection link;
    AVDeviceInfoList *list;
    const char *server;
    char *default_name;
    int output,error;
} PulseQuery;
static PulseQuery *query(uint64_t h){return (void *)(uintptr_t)h;}
static void append_device(PulseQuery *q,const char *name,const char *description)
{
    if(q->error || !name)return;
    AVDeviceInfo *d=av_mallocz(sizeof(*d));
    if(!d){q->error=AVERROR(ENOMEM);return;}
    d->device_name=av_strdup(name);d->device_description=av_strdup(description ? description : name);
    if(d->device_name && d->device_description)q->error=av_dynarray_add_nofree(&q->list->devices,&q->list->nb_devices,d);
    else q->error=AVERROR(ENOMEM);
    if(q->error){av_free(d->device_name);av_free(d->device_description);av_free(d);}
}
static void capture_info(pa_context *c,const pa_source_info *s,int eol,void *data)
{if(eol==0 && s)append_device(data,s->name,s->description);}
static void playback_info(pa_context *c,const pa_sink_info *s,int eol,void *data)
{if(eol==0 && s)append_device(data,s->name,s->description);}
static void default_info(pa_context *c,const pa_server_info *server,void *data)
{
    PulseQuery *j=data;
    if(!server){j->error=AVERROR_EXTERNAL;return;}
    const char *name=j->output?server->default_sink_name:server->default_source_name;
    if(name && !(j->default_name=av_strdup(name)))j->error=AVERROR(ENOMEM);
}
bool ff_pctx_connect_query(uint64_t h,uint64_t *code)
{PulseQuery *q=query(h);*code=ff_pulse_audio_connect_context(&q->link.loop,&q->link.context,q->server,"Query devices");return true;}
bool ff_pctx_request(uint64_t h,uint64_t stage,uint64_t *op)
{
    PulseQuery *q=query(h);pa_operation *pending;
    if(stage)pending=pa_context_get_server_info(q->link.context,default_info,q);
    else if(q->output)pending=pa_context_get_sink_info_list(q->link.context,playback_info,q);
    else pending=pa_context_get_source_info_list(q->link.context,capture_info,q);
    *op=(uintptr_t)pending;return true;
}
bool ff_pctx_op_state(uint64_t op,uint64_t *state)
{return vive_pctx_state(pa_operation_get_state((void *)(uintptr_t)op),PA_OPERATION_DONE,PA_OPERATION_CANCELLED,PA_OPERATION_CANCELLED,state);}
bool ff_pctx_unref(uint64_t op){pa_operation_unref((void *)(uintptr_t)op);return true;}
bool ff_pctx_query_step(uint64_t h,uint64_t *ok){*ok=pa_mainloop_iterate(query(h)->link.loop,1,NULL)>=0;return true;}
bool ff_pctx_status(uint64_t h,uint64_t *code){*code=query(h)->error;return true;}
bool ff_pctx_count(uint64_t h,uint64_t *n){*n=query(h)->list->nb_devices;return true;}
bool ff_pctx_matches(uint64_t h,uint64_t index,uint64_t *yes)
{PulseQuery *q=query(h);*yes=q->default_name && !strcmp(q->default_name,q->list->devices[index]->device_name);return true;}
bool ff_pctx_index(uint64_t h,uint64_t index){query(h)->list->default_device=index;return true;}
bool ff_pctx_release_query(uint64_t h)
{PulseQuery *q=query(h);av_free(q->default_name);ff_pulse_audio_disconnect_context(&q->link.loop,&q->link.context);return true;}
int ff_pulse_audio_get_devices(AVDeviceInfoList *list,const char *server,int output)
{
    if(!list)return AVERROR(EINVAL);
    list->nb_devices=0;list->devices=NULL;
    PulseQuery q={.list=list,.server=server,.output=output};uint64_t code;
    return vive_pctx_query((uintptr_t)&q,AVERROR_EXTERNAL,&code) ? (int)code:AVERROR_BUG;
}
