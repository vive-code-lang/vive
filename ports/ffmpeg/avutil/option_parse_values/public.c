/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/channel_layout.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <inttypes.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef struct Fields {
    const AVClass *class;
    int size[2], pixel, sample, flag, number;
    AVRational rate;
    int64_t duration;
    uint8_t rgba[4];
    AVChannelLayout layout;
    char *text;
    uint8_t *binary;
    int binary_length;
    AVDictionary *dict;
} Fields;
#define F(name, field, kind, init, low, high) {name,NULL,offsetof(Fields,field),AV_OPT_TYPE_##kind,init,low,high}
static const AVOption options[] = {
    F("size",size,IMAGE_SIZE,{.str="qcif"},-1,INT_MAX),
    F("pixel",pixel,PIXEL_FMT,{.i64=-1},-1,32), F("legacy",pixel,PIXEL_FMT,{.i64=0},0,0),
    F("sample",sample,SAMPLE_FMT,{.i64=0},0.9,4.75),
    F("flag",flag,BOOL,{.i64=-1},-1,1), F("positive",flag,BOOL,{.i64=0},0,1),
    F("duration",duration,DURATION,{.i64=0},-2000000,5000000),
    F("rate",rate,VIDEO_RATE,{.str="25"},0.01,300), F("rgba",rgba,COLOR,{.str="red"},0,0),
    F("layout",layout,CHLAYOUT,{.str="mono"},0,0), F("int",number,INT,{.i64=7},-90,90),
    F("string",text,STRING,{.str="seed"},0,0), F("binary",binary,BINARY,{.str="abcd"},0,0),
    F("dict",dict,DICT,{.str="a=b"},0,0), {0},
};
static const AVClass fields_class = {.class_name="fields",.item_name=av_default_item_name,
    .option=options,.version=LIBAVUTIL_VERSION_INT};

static int raw_log_formats;

static void logger(void *context, int level, const char *format, va_list args)
{
    printf("log %d ",level);
    if(raw_log_formats) fputs(format,stdout); else vprintf(format,args);
}
static void state(Fields *s, const char *key, const char *value, int status)
{
    printf("%s [%s] %d size %d,%d pix %d sample %d bool %d rate %d/%d time %"PRId64
           " color %02x%02x%02x%02x layout %d/%d", key,value?value:"(null)",status,
           s->size[0],s->size[1],s->pixel,s->sample,s->flag,s->rate.num,s->rate.den,
           s->duration,s->rgba[0],s->rgba[1],s->rgba[2],s->rgba[3],s->layout.order,s->layout.nb_channels);
    if(s->layout.order==AV_CHANNEL_ORDER_CUSTOM && s->layout.u.map && s->layout.nb_channels)
        printf(" %d",s->layout.u.map[0].id);
    printf(" int %d title %s binary %d dict %d\n",s->number,s->text?s->text:"(null)",
           s->binary_length,av_dict_count(s->dict));
}
static void assign(Fields *s,const char *key,const char *value)
{
    int status=av_opt_set(s,key,value,0);
    state(s,key,value,status);
}

static void channel_input(int borrowed)
{
    const char *forms[]={"stereo","FL+FC","bad_alias","FL+invalid"};
    for(unsigned i=0;i<sizeof(forms)/sizeof(*forms);i++){
        Fields s={.class=&fields_class};
        av_channel_layout_custom_init(&s.layout,4);
        strcpy(s.layout.u.map[1].name,forms[i]);
        s.layout.u.map[1].id=AV_CHAN_FRONT_LEFT;
        int status=av_opt_set(&s,"layout",borrowed?s.layout.u.map[1].name:forms[i],0);
        state(&s,"channel input",forms[i],status);
        av_channel_layout_uninit(&s.layout);
    }
}
int main(int argc,char **argv)
{
    av_log_set_callback(logger);
    raw_log_formats = argc>1 && !strcmp(argv[1],"log-formats");
    if(argc>1 && !raw_log_formats){channel_input(!strcmp(argv[1],"borrowed"));return 0;}
    const struct {const char *key;const char **values;} sets[]={
        {"size",(const char*[]){"none","qcif","17x31","0x2","6:8","NONE","",NULL}},
        {"rate",(const char*[]){"ntsc","30000/1001","24","0","1/0","1000/1","",NULL}},
        {"rgba",(const char*[]){"red","Blue@0.5","#84a01d78","0x0011fe","wat","",NULL}},
        {"flag",(const char*[]){"auto","AUTO","True","ENABLE","enabled","OFF","n","No","2","",
            "  +1","00","-1","-2","0x1","0 ","4294967296","9223372036854775808",NULL}},
        {"positive",(const char*[]){"auto","false","yes","-1","1",NULL}},
        {"pixel",(const char*[]){"none","NONE","yuv420p","rgb24","1","01","0x2","0b10","-1","32","40",
            "4294967296","0xffffffff","1 ","",NULL}},
        {"legacy",(const char*[]){"none","yuv420p","2","5","2147483647",NULL}},
        {"sample",(const char*[]){"none","s16","fltp","3","4","5","0xff","",NULL}},
        {"duration",(const char*[]){"2s","-2.25","0.000001","4.999999","5","5.000001","1:02.3",
            "500ms","3 us","nope","",NULL}},
        {"layout",(const char*[]){"mono","stereo","FL+FR","ambisonic 1+stereo","3C","invalid","",NULL}},
        {"int",(const char*[]){"7+2","max","invalid",NULL}},
        {"string",(const char*[]){"hello","",NULL}},
        {"binary",(const char*[]){"02cafe","01g2","",NULL}},
        {"dict",(const char*[]){"a=b:c=d","malformed","",NULL}},
    };
    Fields s={.class=&fields_class};
    av_opt_set_defaults(&s);
    state(&s,"defaults","",0);
    for(unsigned i=0;i<sizeof(sets)/sizeof(*sets);i++){
        for(const char **v=sets[i].values;*v;v++)assign(&s,sets[i].key,*v);
        assign(&s,sets[i].key,NULL);
    }
    av_channel_layout_custom_init(&s.layout,128);
    av_max_alloc(32);
    assign(&s,"layout","stereo");
    assign(&s,"duration","1");
    av_max_alloc(INT_MAX);
    av_opt_free(&s);
    return 0;
}
