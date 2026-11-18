/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/channel_layout.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef struct Media {
    const AVClass *class;
    int size[2];
    enum AVPixelFormat pixel;
    enum AVSampleFormat sample;
    AVRational rate, q;
    AVChannelLayout layout;
    struct Media *child;
} Media;
#define OPT(name,field,type,lo,hi,flags) {name,NULL,offsetof(Media,field),AV_OPT_TYPE_##type,{0},lo,hi,flags}
static const AVOption options[] = {
    OPT("size",size,IMAGE_SIZE,-1,100,0), OPT("locked",size,IMAGE_SIZE,-1,100,AV_OPT_FLAG_READONLY),
    OPT("pix",pixel,PIXEL_FMT,-1,300,0), OPT("legacy",pixel,PIXEL_FMT,0,0,0),
    OPT("fractional",sample,SAMPLE_FMT,1.75,4.875,0), OPT("rate",rate,VIDEO_RATE,0,300,0),
    OPT("q",q,RATIONAL,0,300,0), OPT("layout",layout,CHLAYOUT,0,0,0), {0},
};
static const AVOption child_options[] = {
    OPT("child_size",size,IMAGE_SIZE,0,0,0), OPT("size",size,IMAGE_SIZE,0,0,0),
    OPT("child_layout",layout,CHLAYOUT,0,0,0), {0},
};
static void *next_child(void *obj, void *prev) { return prev ? NULL : ((Media *)obj)->child; }
static const AVClass child_class = { .class_name="child", .item_name=av_default_item_name,
    .option=child_options, .version=LIBAVUTIL_VERSION_INT };
static const AVClass root_class = { .class_name="root", .item_name=av_default_item_name,
    .option=options, .version=LIBAVUTIL_VERSION_INT, .child_next=next_child };
static void logger(void *obj, int level, const char *format, va_list args)
{
    printf("log %d %s ", level, obj ? (*(const AVClass **)obj)->class_name : "-");
    vprintf(format, args);
}
static void images(Media *root)
{
    static const int sizes[][2] = {{0,0}, {7,9}, {-1,4}, {1,INT_MIN}, {INT_MAX,INT_MAX}};
    static const char *const names[] = {"size", "child_size", "locked", "pix", "missing"};
    for (unsigned i=0;i<sizeof(names)/sizeof(*names);i++) for (int children=0;children<=1;children++)
        for (unsigned j=0;j<sizeof(sizes)/sizeof(*sizes);j++) {
            int w=-13,h=-17;
            int set=av_opt_set_image_size(root,names[i],sizes[j][0],sizes[j][1],children);
            int get=av_opt_get_image_size(root,names[i],children,&w,&h);
            printf("%s %d %u %d %d %d %d\n",names[i],children,j,set,get,w,h);
        }
    for (unsigned mask=0;mask<4;mask++) {
        int w=-1,h=-2;
        int ret=av_opt_get_image_size(root,"size",0,mask&1?&w:NULL,mask&2?&h:NULL);
        printf("parts %u %d %d %d\n",mask,ret,w,h);
    }
    root->size[0]=7;root->size[1]=11;
    int h=-1,ret=av_opt_get_image_size(root,"size",0,&root->size[1],&h);
    printf("overlap %d %d %d\n",ret,root->size[1],h);
    root->size[1]=13; h=-1;
    ret=av_opt_get_image_size(root,"size",0,&h,&h);
    printf("same target %d %d\n",ret,h);
}
static void formats(Media *root)
{
    const char *keys[]={"pix","legacy","fractional","size","missing"};
    const int values[] = {INT_MIN, -2, -1, 0, 1, 3, 4, 5, AV_SAMPLE_FMT_NB-1, AV_SAMPLE_FMT_NB,
                          AV_PIX_FMT_NB-1, AV_PIX_FMT_NB, INT_MAX};
    for (unsigned i=0;i<sizeof(keys)/sizeof(*keys);i++) for (unsigned j=0;j<sizeof(values)/sizeof(*values);j++) {
        int v=values[j];
        enum AVPixelFormat pix=AV_PIX_FMT_NONE;enum AVSampleFormat smp=AV_SAMPLE_FMT_NONE;
        int sp=av_opt_set_pixel_fmt(root,keys[i],v,0), gp=av_opt_get_pixel_fmt(root,keys[i],0,&pix);
        int ss=av_opt_set_sample_fmt(root,keys[i],v,0), gs=av_opt_get_sample_fmt(root,keys[i],0,&smp);
        printf("fmt %u %d %d %d %d %d %d %d\n",i,v,sp,gp,pix,ss,gs,smp);
    }
    const char *rates[]={"rate","q","pix","missing"};
    for (int i=0;i<4;i++) {
        AVRational q={-3,7};
        int a=av_opt_set_video_rate(root,rates[i],(AVRational){24000,1001},0);
        int b=av_opt_get_video_rate(root,rates[i],0,&q);
        printf("rate %s %d %d %d/%d\n",rates[i],a,b,q.num,q.den);
    }
}
static void describe(const char *key, int ret, const AVChannelLayout *cl)
{
    printf("layout %s %d %d %d",key,ret,cl->order,cl->nb_channels);
    if (cl->order==AV_CHANNEL_ORDER_CUSTOM && cl->u.map && cl->nb_channels)
        printf(" %d/%d",cl->u.map[0].id,cl->u.map[cl->nb_channels-1].id);
    printf("\n");
}
static void layouts(Media *root)
{
    AVChannelLayout custom={0},out=AV_CHANNEL_LAYOUT_MONO;
    av_channel_layout_custom_init(&custom,80);
    for (int i=0;i<80;i++) custom.u.map[i].id=i?AV_CHAN_FRONT_RIGHT:AV_CHAN_FRONT_LEFT;
    const char *keys[]={"layout","child_layout","size","missing"};
    for (int i=0;i<4;i++) {
        int ret=av_opt_set_chlayout(root,keys[i],&custom,AV_OPT_SEARCH_CHILDREN);
        describe(keys[i],ret,i==1?&root->child->layout:&root->layout);
        ret=av_opt_get_chlayout(root,keys[i],AV_OPT_SEARCH_CHILDREN,&out);
        describe(keys[i],ret,&out);
    }
    int ret=av_opt_set_chlayout(root,"layout",&root->layout,0);
    describe("self",ret,&root->layout);
    av_max_alloc(32);
    ret=av_opt_set_chlayout(root,"layout",&custom,0);
    describe("refused set",ret,&root->layout);
    ret=av_opt_get_chlayout(root,"child_layout",AV_OPT_SEARCH_CHILDREN,&out);
    describe("refused get",ret,&out);
    av_max_alloc(INT_MAX);
    av_channel_layout_uninit(&out);av_channel_layout_uninit(&custom);
    av_channel_layout_uninit(&root->layout);av_channel_layout_uninit(&root->child->layout);
}
int main(void)
{
    Media child={.class=&child_class},root={.class=&root_class,.child=&child};
    av_log_set_callback(logger);
    images(&root);formats(&root);layouts(&root);
    return 0;
}
