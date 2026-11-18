/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavdevice/avdevice.h"
#include "libavdevice/internal.h"
#include "libavformat/demux.h"
#include "libavformat/mux.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

typedef struct Fixture { const AVClass *class; int level; } Fixture;
static const AVOption options[] = {
    { "level", "fixture level", offsetof(Fixture, level), AV_OPT_TYPE_INT, { .i64 = 7 }, 0, 10 }, { NULL }
};
static const AVClass iclass = { .class_name="fixture-in", .item_name=av_default_item_name, .option=options,
    .version=LIBAVUTIL_VERSION_INT, .category=AV_CLASS_CATEGORY_DEVICE_AUDIO_INPUT };
static const AVClass oclass = { .class_name="fixture-out", .item_name=av_default_item_name, .option=options,
    .version=LIBAVUTIL_VERSION_INT, .category=AV_CLASS_CATEGORY_DEVICE_VIDEO_OUTPUT };
static int fail, messages;
static unsigned char payload[] = {0,255,4,0};
static int message(AVFormatContext *s, int type, void *data, size_t length)
{
    printf("callback %d %zu %d\n", type, length, data == payload);
    messages++;
    return fail ? AVERROR(EPIPE) : 31;
}
static int list(AVFormatContext *s, AVDeviceInfoList *l)
{
    printf("list level %d initial %d/%d\n", ((Fixture*)s->priv_data)->level, l->nb_devices, l->default_device);
    l->devices = av_calloc(3, sizeof(*l->devices));
    if (!l->devices) return AVERROR(ENOMEM);
    l->nb_devices = 3;
    for (int i = 0; i < 3; i += 2) {
        AVDeviceInfo *d = l->devices[i] = av_mallocz(sizeof(*d));
        if (!d) return AVERROR(ENOMEM);
        d->device_name = av_strdup(i ? "second" : "first");
        d->device_description = av_strdup("synthetic");
        d->media_types = av_calloc(1, sizeof(*d->media_types));
        d->nb_media_types = 1;
    }
    l->default_device = 2;
    return fail ? AVERROR(EIO) : 0;
}
static const FFInputFormat input = { .p.name="fixture-in", .p.priv_class=&iclass,
    .priv_data_size=sizeof(Fixture), .get_device_list=list };
static const FFOutputFormat output = { .p.name="fixture-out", .p.priv_class=&oclass,
    .priv_data_size=sizeof(Fixture), .get_device_list=list, .control_message=message };
static const FFInputFormat no_input = { .p.name="no-list", .p.priv_class=&iclass };
static const FFOutputFormat no_output = { .p.name="no-list", .p.priv_class=&oclass };

static void listing(int out, const char *value, int refuse)
{
    AVDictionary *opts = NULL;
    AVDeviceInfoList *l = NULL;
    av_dict_set(&opts, "level", value, 0);
    fail = refuse;
    int result = out ? avdevice_list_output_sinks(&output.p, NULL, opts, &l)
                     : avdevice_list_input_sources(&input.p, NULL, opts, &l);
    printf("listing %d %s %d -> %d %d", out, av_dict_get(opts, "level", NULL, 0)->value, refuse, result, l != NULL);
    if (l) printf(" %d %s %s", l->default_device, l->devices[0]->device_name, l->devices[2]->device_name);
    avdevice_free_list_devices(&l);
    avdevice_free_list_devices(&l);
    printf(" cleared %d\n", !l);
    av_dict_free(&opts);
}
int main(void)
{
    avdevice_register_all();
    avdevice_register_all();
    const AVInputFormat *f = NULL;
    int audio = 0, video = 0;
    while ((f = av_input_audio_device_next(f))) audio += !strcmp(f->name, "lavfi");
    while ((f = av_input_video_device_next(f))) video += !strcmp(f->name, "lavfi");
    const AVOutputFormat *o = NULL;
    while ((o = av_output_audio_device_next(o))) {}
    while ((o = av_output_video_device_next(o))) {}
    printf("lavfi registration %d audio %d video %d\n", av_find_input_format("lavfi") != NULL, audio, video);
    AVFormatContext context = { .oformat = &output.p, .control_message_cb = message };
    for (fail = 0; fail <= 1; fail++) {
        int a = avdevice_app_to_dev_control_message(&context, AV_APP_TO_DEV_TOGGLE_MUTE, payload, sizeof(payload));
        int b = avdevice_dev_to_app_control_message(&context, AV_DEV_TO_APP_MUTE_STATE_CHANGED, payload, sizeof(payload));
        printf("messages %d %d\n", a, b);
    }
    context.oformat=&no_output.p;
    context.control_message_cb=NULL;
    printf("absent %d %d\n", avdevice_app_to_dev_control_message(&context, AV_APP_TO_DEV_TOGGLE_MUTE, NULL, 0),
           avdevice_dev_to_app_control_message(&context, AV_DEV_TO_APP_MUTE_STATE_CHANGED, NULL, 0));
    for (int out=0; out<2; out++) { listing(out,"9",0); listing(out,"4",1); listing(out,"invalid",0); }
    AVDeviceInfoList *l=(void *)(uintptr_t)1;
    context.iformat=&input.p;
    int ret=avdevice_list_devices(&context,&l);
    printf("unsupported mixed %d cleared %d\n",ret,!l);
    context.oformat=NULL; context.iformat=&no_input.p;
    ret=avdevice_list_devices(&context,&l);
    printf("absent input %d %d\n",ret,!l);
    context.iformat=&input.p;
    av_max_alloc(1); ret=avdevice_list_devices(&context,&l); av_max_alloc(INT_MAX);
    printf("allocation %d %d\n",ret,!l);
    for (int i=0;i<3;i++) {
        AVFormatContext *s=(void *)(uintptr_t)1;
        ret=ff_alloc_input_device_context(&s,NULL,i==0 ? NULL : i==1 ? "not-a-device" : "lavfi");
        printf("lookup %d %d %d\n",i,ret,s!=NULL);
        avformat_free_context(s);
    }
    return !(audio==1 && video==1 && messages==4);
}
